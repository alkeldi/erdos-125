module

public import Solution.PolynomialBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounds for a deformation with parameters -/

@[expose] public section
noncomputable section
namespace Erdos125.Elimination
open Finset Real Filter

/-! ## Coefficient bounds for elimination with parameters

A matrix entry acts on the determinant expansion by shifts in one
variable at a time. Only the degree in the test variable and the total
degree in the parameters matter.
-/

section
open Polynomial Matrix
open scoped Classical

abbrev Series (r : ℕ) := (Form r)[X][X]

variable {r n : ℕ} {H K : ℝ} {P Q : Series r}

def Box (n : ℕ) (H : ℝ) (P : Series r) :=
  ∀ i, (P.coeff i).natDegree ≤ n ∧ ∀ j, Small n H ((P.coeff i).coeff j)

private theorem zero_box (n : ℕ) (h : 0 ≤ H) : Box n H (0 : Series r) := by
  intro i
  simp [Small,h]

theorem Box.inc (hp : Box n H P) {k : ℕ} (he : n ≤ k) (hk : H ≤ K) : Box k K P :=
  fun i => ⟨(hp i).1.trans he,fun j => ((hp i).2 j).weaken he hk⟩

theorem Box.add (hp : Box n H P) (hq : Box n K Q) : Box n (H+K) (P+Q) := by
  intro i
  rw [coeff_add]
  refine ⟨natDegree_add_le _ _ |>.trans (max_le (hp i).1 (hq i).1),fun j => ?_⟩
  rw [coeff_add]
  have h := (hp i).2 j
  have h' := (hq i).2 j
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le h.1 h'.1),fun a => ?_⟩
  rw [AddMonoidAlgebra.coeff_add,add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h.2 _) (h'.2 _))

theorem Box.neg (hp : Box n H P) : Box n H (-P) := by
  intro i
  rw [coeff_neg,natDegree_neg]
  refine ⟨(hp i).1,fun j => ?_⟩
  rw [coeff_neg]
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact ((hp i).2 j).1,fun a => ?_⟩
  rw [AddMonoidAlgebra.coeff_neg,neg_apply,Int.cast_neg,abs_neg]
  exact ((hp i).2 j).2 _

theorem Box.time (hp : Box n H P) (hh : 0 ≤ H) : Box n H (X * P) := by
  rintro (_|i)
  · simp [Small,hh]
  rw [coeff_X_mul]
  exact hp i

theorem Box.rest (hp : Box n H P) (hh : 0 ≤ H) : Box n (H+H) ((1-X)*P) := by
  rw [show (1-X)*P = P + -(X*P) by ring]
  exact hp.add (hp.time hh).neg

theorem Box.test (hp : Box n H P) (hh : 0 ≤ H) : Box (n+1) H (C X * P) := by
  intro i
  rw [coeff_C_mul]
  constructor
  · apply (natDegree_mul_le).trans
    rw [natDegree_X,add_comm]
    exact Nat.add_le_add_right (hp i).1 1
  rintro (_|j)
  · simp [Small,hh]
  rw [coeff_X_mul]
  exact ((hp i).2 j).weaken (Nat.le_succ _) le_rfl

theorem Box.param (hp : Box n H P) (hh : 0 ≤ H) (l : Fin r) :
    Box (n+1) H (C (C (MvPolynomial.X l)) * P) := by
  intro i
  rw [coeff_C_mul]
  refine ⟨(natDegree_C_mul_le _ _).trans ((hp i).1.trans (Nat.le_succ _)),fun j => ?_⟩
  rw [coeff_C_mul]
  have ha := (hp i).2 j
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_,fun a => ?_⟩
  · rw [MvPolynomial.totalDegree_X,add_comm]
    exact Nat.add_le_add_right ha.1 1
  rw [MvPolynomial.coeff_X_mul']
  split
  · exact ha.2 _
  simp [hh]

def scalar (a : ℤ) : Series r := C (C (MvPolynomial.C a))

theorem Box.scale (hp : Box n H P) {a : ℤ} (ha : |(a:ℝ)| ≤ K) :
    Box n (K*H) (scalar a * P) := by
  intro i
  rw [scalar,coeff_C_mul]
  refine ⟨(natDegree_C_mul_le _ _).trans (hp i).1,fun j => ?_⟩
  rw [coeff_C_mul]
  have h := (hp i).2 j
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_,fun m => ?_⟩
  · rw [MvPolynomial.totalDegree_C,zero_add]; exact h.1
  rw [MvPolynomial.coeff_C_mul,Int.cast_mul,abs_mul]
  exact mul_le_mul ha (h.2 _) (abs_nonneg _) ((abs_nonneg _).trans ha)

def Step (K : ℝ) (Q : Series r) :=
  ∀ {n H} {P : Series r}, 0 ≤ H → Box n H P → Box (n+1) (K*H) (Q*P)

theorem det_box {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Series r))
    (hk : 0 ≤ K) (hm : ∀ i j, Step K (M i j)) :
    let D := Fintype.card ι
    Box D ((D.factorial:ℝ)*K^D) M.det := by
  intro D
  have hp (σ : Equiv.Perm ι) (s : Finset ι) : Box s.card (K^s.card) (∏ i ∈ s, M (σ i) i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty,card_empty,pow_zero]
      intro i
      rw [coeff_one]
      split
      · refine ⟨by simp,fun j => ?_⟩
        rw [coeff_one]
        split
        · simpa using (small_const (z := 1) (r := r) (A := 1) (by norm_num))
        simp [Small]
      simp [Small]
    | @insert a s ha ih =>
      rw [prod_insert ha,card_insert_of_notMem ha,pow_succ']
      exact hm _ _ (by positivity) ih
  let f := fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ):Series r) * ∏ i, M (σ i) i
  have hf (σ) : Box D (K^D) (f σ) := by
    have h := hp σ univ
    rw [card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
    · simpa [f,he] using h
    simp only [f,he,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
    rw [show (-1:Series r) * (∏ i, M (σ i) i) = -(∏ i, M (σ i) i) by ring]
    exact h.neg
  have hs (s : Finset (Equiv.Perm ι)) : Box D (s.card*K^D) (∑ σ ∈ s, f σ) := by
    induction s using Finset.induction_on with
    | empty => simp; exact zero_box _ le_rfl
    | @insert a s ha ih =>
      rw [sum_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (hf a).add ih
  simpa only [Matrix.det_apply',card_univ,Fintype.card_perm] using hs univ

end

/-! ## Moving along the zero set of a nonnegative polynomial

Tilt a strictly convex power sum by a linear functional. Varying the
functional moves the minimum. The tilt disappears at t = 1, which
gives a diagonal system for elimination.
-/

section
open MvPolynomial Topology Metric
open scoped Classical

variable {r d : ℕ}

private def tilt (d : ℕ) (p x : ℝ) := x^(d+1) / (d+1) - p*x

private theorem tilt_deriv (p x : ℝ) : HasDerivAt (tilt d p) (x^d-p) x := by
  have h := (((hasDerivAt_id' x).fun_pow (d+1)).div_const ((d:ℝ)+1)).fun_sub
    ((hasDerivAt_id' x).const_mul p)
  change HasDerivAt (fun a : ℝ => a^(d+1) / (d+1) - p*a) _ _
  simpa [mul_div_cancel_left₀ _ (by positivity : (d:ℝ)+1 ≠ 0)] using h

private theorem tilt_lt (hd : Odd d) {a b : ℝ} (hne : b ≠ a) :
    tilt d (a^d) a < tilt d (a^d) b := by
  have hc : Continuous (tilt d (a^d)) := continuous_iff_continuousAt.mpr
    fun _ => (tilt_deriv _ _).continuousAt
  rcases hne.lt_or_gt with h|h
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn
      (fun x _ => tilt_deriv (d := d) (a^d) x)
    have hs := sub_neg.mpr (hd.strictMono_pow hc.2)
    apply sub_neg.mp
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
    exact mul_neg_of_neg_of_pos hs (sub_pos.mpr h)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn
    (fun x _ => tilt_deriv (d := d) (a^d) x)
  have hs := sub_pos.mpr (hd.strictMono_pow hc.1)
  apply sub_pos.mp
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact mul_pos hs (sub_pos.mpr h)

private def bias (d : ℕ) (p x : Fin r → ℝ) := ∑ i, tilt d (p i) (x i)

private theorem bias_lt (hd : Odd d) {a b : Fin r → ℝ} (hne : b ≠ a) :
    bias d (fun i => a i^d) a < bias d (fun i => a i^d) b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,tilt_lt hd hi⟩
  by_cases he : b j = a j
  · rw [he]
  exact (tilt_lt hd he).le

private def objective (d : ℕ) (F : Form r) (p : Fin r → ℝ) (t : ℝ) (x : Fin r → ℝ) :=
  t * bias d (fun i => (1-t)*p i) x + (1-t)*value x F

private theorem critical {p x : Fin r → ℝ} {t : ℝ} {F : Form r}
    (h : IsLocalMin (objective d F p t) x) (i : Fin r) :
    t*x i^d + (1-t)*(value x (pderiv i F)-t*p i) = 0 := by
  have hm : IsLocalMin (objective d F p t ∘ Function.update x i) (x i) :=
    IsLocalMin.comp_continuous (by simpa using h)
      ((continuous_update i).comp (continuous_const.prodMk continuous_id)).continuousAt
  let u := fun j => (1-t)*p j
  have hb : HasDerivAt (fun a => bias d u (Function.update x i a)) (x i^d-u i) (x i) := by
    have hu (j : Fin r) (_ : j ∈ univ) :
        HasDerivAt (fun a => tilt d (u j) (Function.update x i a j))
          (if j = i then x i^d-u i else 0) (x i) := by
      by_cases he : j = i
      · simpa [he] using tilt_deriv (d := d) (u i) (x i)
      simp only [Function.update_of_ne he,ite_eq_right he]
      exact hasDerivAt_const _ _
    simpa [bias] using HasDerivAt.fun_sum hu
  have he := hm.hasDerivAt_eq_zero ((hb.const_mul t).add ((partial_deriv F x i).const_mul (1-t)))
  unfold u at he
  linear_combination he

def LimitPoint (d : ℕ) (F : Form r) (p w : Fin r → ℝ) :=
  ∃ (t : ℕ → ℝ) (x : ℕ → Fin r → ℝ), (∀ j, t j ≠ 0) ∧
    Tendsto t atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 w) ∧
    ∀ j i, t j*x j i^d + (1-t j)*(value (x j) (pderiv i F)-t j*p i) = 0

theorem nearby {F : Form r} {y : Fin r → ℝ} {U : Set (Fin r → ℝ)}
    (hd : Odd d) (hf : ∀ x, 0 ≤ value x F) (hy : value y F = 0) (hu : U ∈ 𝓝 y) :
    ∀ᶠ p in 𝓝 (fun i => y i^d), ∃ w ∈ U, value w F = 0 ∧ LimitPoint d F p w := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  have hK := isCompact_closedBall y ε
  let q := fun i => y i^d
  let V := {z : (Fin r → ℝ) × (Fin r → ℝ) | bias d z.1 y < bias d z.1 z.2}
  have hv : IsOpen V := by
    apply isOpen_lt <;> unfold bias tilt <;> fun_prop
  obtain ⟨W,T,hW,_,hw,hT,h⟩ := generalized_tube_lemma (isCompact_singleton (x := q))
    (hK.diff isOpen_ball) hv (by
      rintro ⟨p,x⟩ ⟨(hp : p = q),_,hx⟩
      subst p
      exact bias_lt hd (fun e => hx (by change x = y at e; rw [e]; exact mem_ball_self hε)))
  filter_upwards [hW.mem_nhds (hw (Set.mem_singleton q))] with p hp
  have hc : Continuous (fun z : ℝ × (Fin r → ℝ) => objective d F p z.1 z.2) := by
    have := continuous_value F
    unfold objective bias tilt
    fun_prop
  have hb : Continuous (fun z : ℝ × (Fin r → ℝ) =>
      bias d (fun i => (1-z.1)*p i) z.2) := by unfold bias tilt; fun_prop
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hy₀ := mem_closedBall_self hε.le (x := y)
  choose x hmem hm using fun j => hK.exists_isMinOn ⟨y,hy₀⟩
    (hc.comp (continuous_const (y := t j) |>.prodMk continuous_id)).continuousOn
  obtain ⟨w,hw',φ,hφ,hx⟩ := hK.tendsto_subseq hmem
  have htφ := ht'.comp hφ.tendsto_atTop
  have h₁ := le_of_tendsto_of_tendsto' ((hc.tendsto _).comp (htφ.prodMk_nhds hx))
    ((hc.tendsto _).comp (htφ.prodMk_nhds (tendsto_const_nhds (x := y)))) (fun j => hm (φ j) hy₀)
  have h₂ := le_of_tendsto_of_tendsto ((hb.tendsto _).comp (htφ.prodMk_nhds hx))
    ((hb.tendsto _).comp (htφ.prodMk_nhds (tendsto_const_nhds (x := y)))) (by
      filter_upwards [htφ.eventually (gt_mem_nhds zero_lt_one)] with j hj
      have hu := hm (φ j) hy₀
      change objective d F p (t (φ j)) (x (φ j)) ≤ objective d F p (t (φ j)) y at hu
      simp only [objective,hy,mul_zero,add_zero] at hu
      exact le_of_mul_le_mul_left (le_trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hj.le) (hf (x (φ j))))) hu) (ht (φ j)))
  simp only [sub_zero,one_mul] at h₂
  have hi : w ∈ ball y ε := by
    by_contra hn
    exact (show bias d p y < bias d p w from @h (p,w) ⟨hp,hT ⟨hw',hn⟩⟩).not_ge h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually (isOpen_ball.eventually_mem hi))
  refine ⟨w,he hi,le_antisymm ?_ (hf w),t ∘ φ ∘ (· + N),x ∘ φ ∘ (· + N),
    fun j => (ht _).ne',htφ.comp (tendsto_add_atTop_nat N),hx.comp (tendsto_add_atTop_nat N),
    fun j => critical ((hm (φ (j+N))).isLocalMin
      (closedBall_mem_nhds_of_mem (hN _ (Nat.le_add_left N j))))⟩
  simpa [objective,hy] using h₁

end

/-! ## Test and gradient rows for a moving minimum -/

section
open Polynomial
open scoped Classical

variable {r d n : ℕ} {H : ℝ}

def plug (p : Fin r → ℝ) (t z : ℝ) : Series r →+* ℝ :=
  eval₂RingHom (eval₂RingHom (value p) z) t

@[simp] theorem plug_time (p : Fin r → ℝ) (t z) : plug p t z X = t := eval₂_X _ _
@[simp] theorem plug_test (p : Fin r → ℝ) (t z) : plug p t z (C X) = z := by
  simp [plug]

@[simp] theorem plug_form (p : Fin r → ℝ) (t z) (F : Form r) :
    plug p t z (C (C F)) = value p F := by simp [plug]

@[simp] theorem plug_scalar (p : Fin r → ℝ) (t z) (a : ℤ) :
    plug p t z (scalar a) = a := by simp [scalar]

private def testRow (e a b : ℤ) : Series r :=
  X*(C X * scalar e) + (1-X)*(C X * scalar a - scalar b)

private def gradRow (e a b : ℤ) (i : Fin r) : Series r :=
  X*scalar e + (1-X)*(scalar a - X*(C (C (MvPolynomial.X i))*scalar b))

private theorem test_step {e a b : ℤ} (he : |(e:ℝ)| ≤ H) (ha : |(a:ℝ)| ≤ H)
    (hb : |(b:ℝ)| ≤ H) : Step (5*H) (testRow e a b : Series r) := by
  intro n K P hk hp
  have hh : 0 ≤ H*K := mul_nonneg ((abs_nonneg _).trans he) hk
  unfold testRow
  have h₁ := ((hp.scale he).test hh).time hh
  have h₂ := ((hp.scale ha).test hh).add ((hp.scale hb).inc (Nat.le_succ _) le_rfl).neg
  convert h₁.add (h₂.rest (add_nonneg hh hh)) using 1 <;> ring

private theorem grad_step {e a b : ℤ} (he : |(e:ℝ)| ≤ H) (ha : |(a:ℝ)| ≤ H)
    (hb : |(b:ℝ)| ≤ H) (i : Fin r) : Step (5*H) (gradRow e a b i) := by
  intro n K P hk hp
  have hh : 0 ≤ H*K := mul_nonneg ((abs_nonneg _).trans he) hk
  unfold gradRow
  have h₁ := ((hp.scale he).time hh).inc (Nat.le_succ _) le_rfl
  have h₂ := ((hp.scale ha).inc (Nat.le_succ _) le_rfl).add
    (((hp.scale hb).param hh i).time hh).neg
  convert h₁.add (h₂.rest (add_nonneg hh hh)) using 1 <;> ring

private theorem mono_bound {m : Powers r} (hm : Finsupp.degree m ≤ n) (hh : 1 ≤ H) :
    Small n H (mono m) := by
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans hm,fun j => ?_⟩
  rw [mono,MvPolynomial.coeff_monomial]
  split <;> simp [hh,zero_le_one.trans hh]

private theorem diag (a b : ↥(indices r n)) :
    (↑((mono a.val).coeff b.val):ℝ) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [h,mono]
  have he : a.val ≠ b.val := mt Subtype.ext h
  simp [mono,MvPolynomial.coeff_monomial,h,Ne.symm he]


abbrev Rows (r d : ℕ) := ↥(indices r (r*d+d))

theorem moving_row {F A B : Form r} (hh : 1 ≤ H) (hf : ∀ i, Small d H (MvPolynomial.pderiv i F))
    (ha : Small d H A) (hb : Small d H B) (a : Rows r d) :
    ∃ R : Rows r d → Series r, (∀ b, Step (5*H) (R b)) ∧
      (∀ b p, plug p 1 1 (R b) = if a = b then 1 else 0) ∧
      ∀ p x t z, (∀ i, t*x i^d + (1-t)*(value x (MvPolynomial.pderiv i F)-t*p i) = 0) →
        z*(t+(1-t)*value x A) = (1-t)*value x B →
        ∑ b, plug p t z (R b) * value x (mono b.val) = 0 := by
  have hh₀ := zero_le_one.trans hh
  have hl := in_indices.mp a.property
  have he := mono_bound hl hh
  by_cases h : Finsupp.degree a.val ≤ r*d
  · have h₁ := shift_row hh₀ h ha
    have h₂ := shift_row hh₀ h hb
    refine ⟨fun b => testRow ((mono a.val).coeff b.val) ((A*mono a.val).coeff b.val)
      ((B*mono a.val).coeff b.val), fun b => test_step (he.2 _) (h₁.2 _) (h₂.2 _),
      fun b p => ?_, fun p x t z _ hz => ?_⟩
    · simp [testRow,diag]
    simp only [testRow,map_add,map_sub,map_mul,map_one,plug_time,plug_test,plug_scalar,
      add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [expand he.1,expand h₁.1,expand h₂.1,map_mul,map_mul]
    linear_combination value x (mono a.val) * hz
  obtain ⟨i,hi⟩ := large_power h
  let m := a.val - Finsupp.single i d
  have hm : Finsupp.single i d + m = a.val := add_tsub_cancel_of_le hi
  have hm' : Finsupp.degree m ≤ r*d := by
    rw [← hm,map_add,Finsupp.degree_single] at hl
    omega
  have h₁ := shift_row hh₀ hm' (hf i)
  have h₂ := mono_bound (hm'.trans (Nat.le_add_right _ d)) hh
  refine ⟨fun b => gradRow ((mono a.val).coeff b.val)
    ((MvPolynomial.pderiv i F * mono m).coeff b.val) ((mono m).coeff b.val) i,
    fun b => grad_step (he.2 _) (h₁.2 _) (h₂.2 _) i,
    fun b p => ?_, fun p x t z hx _ => ?_⟩
  · simp [gradRow,diag]
  have hu : mono a.val = MvPolynomial.X i ^ d * mono m := by
    rw [MvPolynomial.X_pow_eq_monomial,mono,mono,MvPolynomial.monomial_mul_monomial,hm,one_mul]
  simp only [gradRow,map_add,map_sub,map_mul,map_one,plug_time,plug_form,plug_scalar,value_X,
    add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [expand he.1,expand h₁.1,expand h₂.1,hu,map_mul,map_mul,map_pow,value_X]
  linear_combination value x (mono m) * hx i

end

/-! ## Eliminating the stationary equations for a quotient

We can first specialize the tilt to a subfield, or leave all
parameters free. The lowest surviving coefficient may change.
-/

section
open Polynomial Topology Matrix
open scoped Classical

variable {r d : ℕ} {F A B : Form r} {p w : Fin r → ℝ} {H : ℝ}

def size (r d : ℕ) := Fintype.card (Rows r d)

def Certificate (d : ℕ) (F A B : Form r) (P : Series r) :=
  (∀ p, plug p 1 1 P = 1) ∧
  ∀ p x t z, (∀ i, t*x i^d + (1-t)*(value x (MvPolynomial.pderiv i F)-t*p i) = 0) →
    z*(t+(1-t)*value x A) = (1-t)*value x B → plug p t z P = 0

theorem certificate (hh : 1 ≤ H) (hf : ∀ i, Small d H (MvPolynomial.pderiv i F))
    (ha : Small d H A) (hb : Small d H B) :
    ∃ P : Series r, Certificate d F A B P ∧
      Box (size r d) (((size r d).factorial:ℝ)*(5*H)^(size r d)) P := by
  choose R hr he hs using moving_row hh hf ha hb
  let M : Matrix (Rows r d) (Rows r d) (Series r) := Matrix.of R
  refine ⟨M.det,⟨fun p => ?_,fun p x t z hx hz => ?_⟩,
    det_box M (by have : 0 ≤ H := zero_le_one.trans hh; positivity) hr⟩
  · have h : (plug p 1 1).mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact he i j p
    refine (RingHom.map_det (plug p 1 1) M).trans ?_
    rw [h,det_one]
  let N := (plug p t z).mapMatrix M
  let v := fun a : Rows r d => value x (mono a.val)
  have hv : v ≠ 0 := by
    intro hh
    have h := congrFun hh ⟨0,by simp⟩
    simp [v,mono] at h
  have hn : N *ᵥ v = 0 := funext fun a => hs a p x t z hx hz
  refine (RingHom.map_det (plug p t z) M).trans ?_
  by_contra h
  have hi := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr h))
  exact hv (hi (hn.trans (mulVec_zero _).symm))

variable {R : Type} [CommRing R] {P : Series r}

private theorem specialization (f : Form r →+* R) (g : R →+* ℝ)
    (hg : g.comp f = value p) (t z : ℝ) :
    atPairOver g t z (P.map (mapRingHom f)) = plug p t z P := by
  have h : (eval₂RingHom g z).comp (mapRingHom f) = eval₂RingHom (value p) z := by
    apply RingHom.ext
    intro Q
    exact (eval₂_map f g z (p := Q)).trans (by rw [hg]; rfl)
  change eval₂ _ _ (_root_.Polynomial.map _ _) = _
  rw [eval₂_map,h]
  rfl

theorem Certificate.nonzero (hc : Certificate d F A B P) (f : Form r →+* R) (g : R →+* ℝ)
    (hg : g.comp f = value p) : (P.map (mapRingHom f)).trailingCoeff ≠ 0 := by
  apply trailingCoeff_ne_zero.mpr
  intro he
  have h := specialization (P := P) f g hg 1 1
  rw [he,map_zero,hc.1] at h
  exact zero_ne_one h

theorem Certificate.root (hc : Certificate d F A B P) (f : Form r →+* R) (g : R →+* ℝ)
    (hg : g.comp f = value p) (hw : LimitPoint d F p w) (ha : value w A ≠ 0) :
    eval₂ g (value w B / value w A) (P.map (mapRingHom f)).trailingCoeff = 0 := by
  obtain ⟨t,x,hn,ht,hx,hs⟩ := hw
  have h (Q : Form r) : Tendsto (fun j => (1-t j)*value (x j) Q) atTop (𝓝 (value w Q)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht).mul
      (((continuous_value Q).tendsto w).comp hx)
  have hd := ht.add (h A)
  rw [zero_add] at hd
  apply first_coeff g hn ht ((h B).div hd ha)
  filter_upwards [hd.eventually_ne ha] with i hi
  rw [specialization f g hg]
  exact hc.2 _ _ _ _ (hs i) (div_mul_cancel₀ _ hi)

theorem quotient_test (hh : 1 ≤ H) (hf : ∀ i, Small d H (MvPolynomial.pderiv i F))
    (ha : Small d H A) (hb : Small d H B) :
    ∃ P : (Form r)[X], P ≠ 0 ∧
      (∀ j, Small (size r d) (((size r d).factorial:ℝ)*(5*H)^(size r d)) (P.coeff j)) ∧
      ∀ p w, LimitPoint d F p w → value w A ≠ 0 →
        eval₂ (value p) (value w B / value w A) P = 0 := by
  obtain ⟨P,hc,hb⟩ := certificate hh hf ha hb
  refine ⟨P.trailingCoeff,trailingCoeff_ne_zero.mpr ?_,(hb _).2,fun p w hw hn => ?_⟩
  · intro he
    have hi := hc.1 0
    rw [he,map_zero] at hi
    exact zero_ne_one hi
  have h := hc.root (RingHom.id _) (value p) rfl hw hn
  simpa using h

end

/-! ## Counting rows without a factor r in the exponential base -/
open scoped Classical

variable {r d h : ℕ}

theorem overhead_le {n : ℕ} (hn : n ≤ d) : overhead r n ≤ size r d := by
  apply Nat.cast_le.mpr
  unfold size Rows
  rw [Fintype.card_coe]
  apply Finset.sup_le
  intro m hm
  refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_
  · apply in_indices.mpr
    have he := mem_antidiagonal.mp (show p ∈ antidiagonal m from hp)
    have h := in_indices.mp hm
    rw [← he,map_add] at h
    omega
  intro p hp q hq he
  have h₁ := mem_antidiagonal.mp (show p ∈ antidiagonal m from hp)
  have h₂ := mem_antidiagonal.mp (show q ∈ antidiagonal m from hq)
  rw [he] at h₁
  exact Prod.ext he (add_left_cancel (h₁.trans h₂.symm))

private theorem weight_sum {D : ℝ} (hd : 0 < D) (n : ℕ) :
    ∑ j : Fin n, exp (j.val * (-(1/D))) ≤ D+1 := by
  let q := exp (-(1/D))
  have hq : q < 1 := exp_lt_one_iff.mpr (by simp; positivity)
  have h : (D+1)*q ≤ D := by
    rw [show q = _ from exp_neg (1/D),← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/D)) hd.le
    rwa [mul_add,mul_one,mul_one_div_cancel hd.ne',add_comm] at he
  simp_rw [exp_natCast_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => q^j)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hq)
  rw [geom_sum_mul_neg]
  have hq₀ : 0 < q := exp_pos _
  linarith [pow_nonneg hq₀.le n]

theorem size_bound (hd : 0 < d) : (size r d:ℝ) ≤ exp (r+1)*(d+1:ℝ)^r := by
  let N := r*d+d
  let f : Rows r d → Fin r → Fin (N+1) := fun a i =>
    ⟨a.val i,Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans (in_indices.mp a.property))⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let g := fun j : Fin (N+1) => exp ((j.val:ℝ) * (-(1/d:ℝ)))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl (a : Rows r d) : exp (-(r+1:ℝ)) ≤ ∏ i, g (f a i) := by
    unfold g
    rw [← exp_sum,← Finset.sum_mul,exp_le_exp]
    have hn := in_indices.mp a.property
    rw [Finsupp.degree_eq_sum] at hn
    have hk : (∑ i, (a.val i:ℝ)) ≤ (r:ℝ)*d+d := by exact_mod_cast hn
    change _ ≤ (∑ i, (a.val i:ℝ)) * _
    rw [mul_neg,neg_le_neg_iff,mul_one_div,div_le_iff₀ hd']
    linarith
  have hu : ∑ x : Fin r → Fin (N+1), ∏ i, g (x i) ≤ ((d:ℝ)+1)^r := by
    rw [← Fintype.prod_sum (fun _ : Fin r => g),prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (weight_sum hd' _) _
  have h : ∑ a : Rows r d, exp (-(r+1:ℝ)) ≤ ((d:ℝ)+1)^r := by
    refine (sum_le_sum (fun a _ => hl a)).trans (le_trans ?_ hu)
    rw [← sum_image (f := fun x => ∏ i, g (x i)) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      prod_nonneg fun _ _ => (exp_pos _).le
  rw [sum_const,card_univ,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm _ (exp _)] at h
  exact h

structure Budget (r h : ℕ) (z : ℝ) where
  T : ℝ
  base : 100*h ≤ T
  rows : (size r (4*h+1):ℝ) ≤ T
  room : T^16 ≤ z

variable {z m : ℝ}

theorem budget (hh : 1 ≤ h) (hz : 100 ≤ z)
    (hb : 100*(r+1)*log (100*h) ≤ log z) : Nonempty (Budget r h z) := by
  let a : ℝ := 100*h
  have ha : 100 ≤ a := by unfold a; linarith [show (1:ℝ) ≤ h by exact_mod_cast hh]
  have h₁ : 1 ≤ a := by linarith
  refine ⟨⟨a^(r+1),le_self_pow₀ h₁ (by omega),?_,?_⟩⟩
  · refine (size_bound (by omega : 0 < 4*h+1)).trans ?_
    rw [exp_add,← mul_one (r:ℝ),exp_natCast_mul,mul_right_comm,pow_succ,← mul_pow]
    have he : exp 1 * ((↑(4*h+1:ℕ):ℝ)+1) ≤ a := by
      push_cast
      unfold a
      nlinarith [show (1:ℝ) ≤ h by exact_mod_cast hh,exp_one_lt_d9]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) (by linarith [exp_one_lt_d9])
      (exp_pos _).le (pow_nonneg (by linarith : 0 ≤ a) _)
  have ha₀ : 0 < a := by linarith
  rw [← log_le_log_iff (by positivity) (by linarith),log_pow,log_pow]
  push_cast
  change 100*((r:ℝ)+1)*log a ≤ log z at hb
  linarith [mul_nonneg (by positivity : 0 ≤ (r:ℝ)+1) (log_nonneg h₁)]

theorem Budget.large (b : Budget r h z) (hh : 1 ≤ h) : 100 ≤ b.T := by
  linarith [b.base,show (1:ℝ) ≤ h by exact_mod_cast hh]

theorem Budget.width (b : Budget r h z) (hh : 1 ≤ h) :
    (↑(4*size r (4*h+1)*size r (4*h+1):ℕ):ℝ) ≤ 2*z^(1/4:ℝ) := by
  have ht := b.large hh
  have ht₀ : 0 ≤ b.T := by linarith
  have hk := rpow_le_rpow (pow_nonneg ht₀ 16) b.room (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← rpow_natCast_mul ht₀,show (↑(16:ℕ):ℝ)*(1/4) = ↑(4:ℕ) by norm_num,rpow_natCast] at hk
  push_cast
  calc
    _ ≤ 4*b.T*b.T := by gcongr <;> exact b.rows
    _ ≤ 2*b.T^4 := by nlinarith [mul_nonneg (sq_nonneg b.T) (show 0 ≤ b.T^2-2 by nlinarith)]
    _ ≤ _ := by linarith

theorem Budget.height (b : Budget r h z) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    let D := size r (4*h+1)
    (D.factorial:ℝ)*(5*exp (b.T^4*m))^D ≤ exp (m*z^2) := by
  intro D
  have ht := b.large hh
  have h₁ : 1 ≤ b.T := by linarith
  have hd : (D:ℝ) ≤ b.T := b.rows
  have h₂ : (D:ℝ) ≤ exp b.T := by linarith [add_one_le_exp b.T]
  have h₃ : 5 ≤ exp b.T := by linarith [add_one_le_exp b.T]
  have hf : (D.factorial:ℝ) ≤ exp b.T ^ D :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow D : (D.factorial:ℝ) ≤ (D:ℝ)^D)
      (pow_le_pow_left₀ (by positivity) h₂ _)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 5*exp (b.T^4*m))
    (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le) D
  refine (mul_le_mul hf hp (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_natCast_mul,← exp_natCast_mul,← exp_add,exp_le_exp]
  have hz := pow_le_pow_right₀ h₁ (by decide : 6 ≤ 16) |>.trans b.room
  have hz₁ := (one_le_pow₀ (n := 6) h₁).trans hz
  have ht₀ : 0 ≤ b.T := by linarith
  have hm₀ : 0 ≤ m := by linarith
  have h₄ := le_mul_of_one_le_right (pow_nonneg (by linarith : 0 ≤ b.T) 4) hm
  have hx : 2*b.T+b.T^4*m ≤ b.T^5*m := by
    have h₅ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ b.T^4*m)
    linarith [le_self_pow₀ h₁ (by decide : 4 ≠ 0)]
  calc
    _ = D*(2*b.T+b.T^4*m) := by ring
    _ ≤ b.T*(b.T^5*m) := mul_le_mul hd hx (by positivity) (by linarith)
    _ = m*b.T^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hz.trans (by nlinarith)) (by linarith)

end Erdos125.Elimination
