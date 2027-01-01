module

public import Solution.ScaleSelection
public import Solution.ShortIntervals
public import Solution.Specialization

/-! # A uniform count on translated intervals -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Two linear forms on the same set of block positions -/

section
open Elimination MvPolynomial
open scoped Classical

variable {r Q n m : ℕ} {S : Finset ℕ}

def Presented (S : Finset ℕ) (u : ℕ → ℚ) (r m : ℕ) :=
  ∃ (w : Fin r → ℝ) (A B : ℕ → Form r), ∀ i ∈ S,
    Small 1 (exp (6*m)) (A i) ∧ Small 1 (exp (6*m)) (B i) ∧
    0 < value w (A i) ∧ 0 < value w (B i) ∧ (u i:ℝ) = value w (B i) / value w (A i)

private def linearBlock (b m : ℕ) (x : ℝ) (U : Finset ℕ) (ind : ℕ → Fin r) : Form r :=
  C (round x) + ∑ j ∈ U, C (blockDigit b m x j) * X (ind j)

private theorem block_small {b : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 4) (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {U : Finset ℕ}
    (hu : (U.card:ℝ) ≤ exp (m:ℝ)) (ind : ℕ → Fin r) :
    Small 1 (exp (6*m)) (linearBlock b m x U ind) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : |(round x:ℝ)| ≤ exp (5*m) := by
    rw [abs_le]
    have ha := abs_le.mp (abs_sub_round x)
    constructor <;> linarith [add_one_le_exp (5*m),hx.1,hx.2]
  have hq : (b:ℝ)^m ≤ exp (4*m) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by
      linarith [log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ)),
        show (b:ℝ) ≤ 4 by exact_mod_cast hb']) (by positivity)
  have hs (j) : Small 1 (exp (4*m)) (C (blockDigit b m x j) * X (ind j)) := by
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]),fun a => ?_⟩
    rw [coeff_C_mul,coeff_X]
    split
    · simpa using (block_digit_bound hb m x j).trans hq
    simp [(exp_pos _).le]
  have hz := small_sum (A := 1) (n := m) (by simpa using hu : (U.card:ℝ) ≤ exp (1*m))
    (fun j _ => hs j)
  norm_num at hz
  have h := (small_const hc).plus hz hm'
  norm_num at h
  exact h

private theorem eval_block {b : ℕ} (hb : 0 < b) (m Q : ℕ) (x : ℝ)
    {U : Finset ℕ} (hu : U ⊆ range Q) (ind : ℕ → Fin r) (w : Fin r → ℝ)
    (hw : ∀ j ∈ U, w (ind j) = ((b:ℝ)^((j+1)*m))⁻¹)
    (hz : ∀ j < Q, j ∉ U → changes b ((j+1)*m) x = changes b (j*m) x) :
    value w (linearBlock b m x U ind) = rounded b (Q*m) x := by
  have hc (z) : value w (C z) = z := eval₂Hom_C _ _ _
  rw [rounded_sum hb m Q x U hu hz,linearBlock,map_add,hc,map_sum]
  congr 1
  exact sum_congr rfl fun j hj => by rw [map_mul,hc,value_X,hw j hj]

theorem common_forms {h : ℕ} (hm : 1 ≤ m) (hQ : (Q:ℝ) ≤ exp (m:ℝ))
    {x : ℕ → ℝ} (hx : ∀ i ∈ S, x i ∈ Set.Icc (1/3:ℝ) 1)
    (hf : Frozen S h (Q*m) x) {U : Finset ℕ} (hu : U ⊆ range Q)
    (hU : ∀ i ∈ S, occupied i m Q (x i) = U) :
    Presented S (freeze (Q*m) x) (2*U.card+1) m := by
  let r := 2*U.card+1
  let e := Fintype.equivFin (Bool × ↥U)
  have hr : Fintype.card (Bool × ↥U) < r := by simp [r]
  let idx := fun (b : Bool) j => if hj : j ∈ U then (e (b,⟨j,hj⟩)).castLE hr.le else (0 : Fin r)
  let y (i) := ratio i * x i
  have H : Function.Injective (fun p : Bool × ↥U => idx p.1 p.2) := by
    intro p q h
    simp [idx] at h
    exact h
  let w := Function.extend (fun p : Bool × ↥U => idx p.1 p.2)
    (fun p => ((if p.1 then (4:ℝ) else 3)^((p.2.val+1)*m))⁻¹) 0
  have hw (b : Bool) (j : ℕ) (hj : j ∈ U) :
      w (idx b j) = ((if b then (4:ℝ) else 3)^((j+1)*m))⁻¹ :=
    H.extend_apply _ _ (b,⟨j,hj⟩)
  let a := fun i => linearBlock 3 m (x i) U (idx false)
  let c := fun i => linearBlock 4 m (y i) U (idx true)
  refine ⟨w,a,c,fun i hi => ?_⟩
  have hz (j) (hj : j < Q) (hj' : j ∉ U) :
      changes 3 ((j+1)*m) (x i) = changes 3 (j*m) (x i) ∧
      changes 4 ((j+1)*m) (y i) = changes 4 (j*m) (y i) := by
    have hv : ¬ pairedChanges i (j*m) (x i) < pairedChanges i ((j+1)*m) (x i) :=
      fun h => hj' (hU i hi ▸ mem_filter.mpr ⟨mem_range.mpr hj,Or.inr h⟩)
    have hl : j*m ≤ (j+1)*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h₁ := changes_mono 3 (x i) hl
    have h₂ := changes_mono 4 (y i) hl
    change ¬ changes 3 (j*m) (x i) + changes 4 (j*m) (y i) < _ + changes 4 ((j+1)*m) (y i) at hv
    dsimp only at h₁ h₂
    omega
  have h₁ : value w (a i) = rounded 3 (Q*m) (x i) :=
    eval_block (by decide) m Q _ hu (idx false) w (by simpa using hw false)
      (fun j hj hj' => (hz j hj hj').1)
  have h₂ : value w (c i) = rounded 4 (Q*m) (y i) :=
    eval_block (by decide) m Q _ hu (idx true) w (by simpa using hw true)
      (fun j hj hj' => (hz j hj hj').2)
  rw [h₁,h₂]
  have ht := (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hu).trans_eq (card_range _))).trans hQ
  have hx' : x i ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [(hx i hi).1],(hx i hi).2⟩
  have hy : y i ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg (by linarith [(ratio_bounds i).1]) hx'.1,
    (mul_le_of_le_one_left hx'.1 (ratio_bounds i).2).trans hx'.2⟩
  exact ⟨block_small (by decide) (by decide) hm hx' ht (idx false),
    block_small (by decide) le_rfl hm hy ht (idx true),hf.1 i hi⟩

end

/-! ## From curves to a count uniform in the translation -/

def CurveCode : Prop :=
  ∃ P : ℝ, 100 ≤ P ∧ ∀ (z : ℝ) (m R h : ℕ), P ≤ z → z ≤ m → 1 ≤ h →
    P*(R+1)*log (P*h) ≤ log z → ∀ S : Finset ℕ, (S.card:ℝ) ≤ exp (2*m) →
    ∀ u : ℕ → ℚ, Presented S u R m → HighQuotients S u (m*z^2) →
      ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v S ∧
        (∀ i ∈ S, (boxSize (v i):ℝ) ≤ exp (2*z^(1/4:ℝ))) ∧
        ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
          (∏ j, u (f j)) = ∏ j, u (g j) → ∀ j, ∑ i, v (f i) j = ∑ i, v (g i) j

private theorem height_room {d m q : ℕ} (hd : 3 ≤ log d) (hf : 2*logFactor ≤ log d)
    (hm : log d ≤ m) (hq : (log d)^4 ≤ (2:ℝ)^q) :
    let H := (m:ℝ)*(log d)^2
    1 ≤ H ∧ H ≤ (↑(2^q*m:ℕ):ℝ) ∧ logFactor * (1+log d)*H ≤ (↑(2^q*m:ℕ):ℝ) := by
  have hf' := logFactor_pos
  have h₁ : 1 ≤ (log d)^2 := by nlinarith
  have h₂ : logFactor*(1+log d) ≤ (log d)^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) m)
  dsimp
  push_cast
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) h₁,?_,?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ log d)
      (by decide : 2 ≤ 4)) (by positivity)).trans h₃
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ m*(log d)^2)).trans ?_
  exact (le_of_eq (by ring)).trans h₃

theorem CurveCode.separated (hc : CurveCode) : SeparatedEncoding := by
  obtain ⟨P,hP,hc⟩ := hc
  obtain ⟨H,hH,ha⟩ := schedules hP
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨H,hH,?_⟩
  filter_upwards [ha,copies_bounds,ht.eventually_ge_atTop P,ht.eventually_ge_atTop (2*logFactor),
    eventually_ge_atTop 1] with d ha hh hd hf hd₀
  change P ≤ log d at hd
  change 2*logFactor ≤ log d at hf
  intro s r hr hu S hs hsep
  have hh' := (hh r hr).2.1
  obtain ⟨a⟩ := ha r hr hu
  obtain ⟨T,ht,hl,m,hm,hmax,x,hx,hgap,U,hU,hR,hocc⟩ := a.select hs
  let Q := 2^a.q
  let n := Q*m
  have h₁ : 3 ≤ log d := by linarith
  have hm' : 3 ≤ m := by exact_mod_cast (h₁.trans hm)
  have hn : 3 ≤ n := hm'.trans (Nat.le_mul_of_pos_left _ (by unfold Q; positivity))
  have hfr := frozen_digits hh' hn (Nat.mul_le_mul_right n a.gap) x hx hgap
  have hT : T ⊆ Icc s (s+d) := ht.trans (hs.trans (filter_subset _ _))
  have hsp : SpacedStarts n T :=
    fun i hi j hj hij => lt_of_le_of_lt (Nat.add_le_add_left hmax i) (hsep i (ht hi) j (ht hj) hij)
  obtain ⟨h₂,h₃,h₄⟩ := height_room h₁ hf hm a.length
  have hhigh := hfr.high hT hsp hh' h₂ h₃ h₄
  have hbin : (Q:ℝ) ≤ exp m := by
    unfold Q
    push_cast
    exact a.bins.trans (exp_le_exp.mpr hm)
  have hp := common_forms (by omega : 1 ≤ m) hbin hx hfr hU hocc
  have hsmall : (T.card:ℝ) ≤ exp (2*m) := by
    have hk := card_le_card hT
    rw [Nat.card_Icc] at hk
    have h₅ : (T.card:ℝ) ≤ d+1 := by exact_mod_cast (show T.card ≤ d+1 by omega)
    have h₆ : (d:ℝ) ≤ exp m := (log_le_iff_le_exp (by positivity : (0:ℝ) < d)).mp hm
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp m,show (3:ℝ) ≤ m by exact_mod_cast hm']
  have hroom : P*((↑(2*U.card+1:ℕ):ℝ)+1)*log (P*copies d r) ≤ log (log d) := by
    push_cast
    have he : 1 ≤ P*copies d r := one_le_mul_of_one_le_of_one_le
      (by linarith) (by exact_mod_cast hh')
    have hp' : 0 ≤ P := by linarith
    have hl' := log_nonneg he
    refine le_trans ?_ a.room
    apply mul_le_mul_of_nonneg_right _ hl'
    apply mul_le_mul_of_nonneg_left _ hp'
    exact_mod_cast (show 2*U.card + 1 + 1 ≤ 2*(a.R+1)+2 by omega)
  obtain ⟨k,v,hi,hw,he⟩ := hc _ _ _ _ hd hm hh' hroom _ hsmall _ hp hhigh
  exact ⟨T,ht,hl,k,v,hi,hw,fun f g hu hv e => he f g hu hv (hfr.2.2 f g hu hv e)⟩

end Erdos125

namespace Erdos125.Elimination
open Finset Real Filter

/-! ## A common point preserving the prescribed relations -/

section
open IntermediateField Polynomial Topology
open scoped Classical

variable {r d : ℕ} {F : Form r} {y : Fin r → ℝ} {H J : ℝ}
  {S : Finset ℕ} {u : ℕ → ℚ} {A B : ℕ → Form r}

private theorem nearby_value {P : Test r} {a : Fin r → ℚ} {q : ℚ} (ha : accepts P a q)
    {f : (Fin r → ℝ) → ℝ} (hf : ContinuousAt f y) (he : f y = q) :
    ∀ᶠ x in 𝓝 y, eval₂ (value (fun i => (a i:ℝ))) (f x) P ≠ 0 := by
  have h : (Rat.castHom ℝ).comp (rational a) = value (fun i => (a i:ℝ)) := by
    ext i <;> simp [rational,MvPolynomial.eval₂Hom_X']
  apply ((P.continuous_eval₂ _).continuousAt.tendsto.comp hf.tendsto).eventually_ne
  rw [he,← h]
  have ha' : (Rat.castHom ℝ) (eval₂ (rational a) q P) ≠ 0 :=
    (map_ne_zero_iff _ (Rat.castHom ℝ).injective).mpr ha
  rwa [hom_eval₂] at ha'

def slope (A B : ℕ → Form r) (x : Fin r → ℝ) (i : ℕ) := value x (B i) / value x (A i)

private theorem quotient_eq (x : Fin r → ℝ) (i j : ℕ) :
    slope A B x i / slope A B x j = value x (B i*A j) / value x (B j*A i) := by
  unfold slope
  rw [div_eq_mul_inv _ (_ / _),inv_div,div_mul_div_comm,map_mul,map_mul,mul_comm (value x (A i))]

set_option maxHeartbeats 500000 in
theorem curve_point (hd : Odd d) (hn : ∀ x, 0 ≤ value x F) (hy : value y F = 0)
    (hh : 1 ≤ H) (hf : ∀ i, Small d H (MvPolynomial.pderiv i F))
    (hc : ((size r d).factorial:ℝ)*(5*H)^(size r d) ≤ exp J)
    (hu : HighQuotients S u J)
    (hv : ∀ i ∈ S, Small d H (A i) ∧ Small d H (B i) ∧
      value y (A i) ≠ 0 ∧ value y (B i) ≠ 0 ∧ slope A B y i = u i)
    (hm : ∀ i ∈ S, ∀ j ∈ S, Small d H (B i*A j)) :
    ∃ x, value x F = 0 ∧ (∀ i ∈ S, value x (A i) ≠ 0) ∧
      ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v S ∧
      (∀ i ∈ S, (boxSize (v i):ℝ) ≤ exp (↑(4*size r d*size r d:ℕ))) ∧
      ∀ h : ℕ, ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
        (∏ j, slope A B x (f j)) = ∏ j, slope A B x (g j) →
        ∀ p, ∑ j, v (f j) p = ∑ j, v (g j) p := by
  let I := {ij : ↥S × ↥S // ij.1.val < ij.2.val}
  let i := fun e : I => e.val.1.val
  let j := fun e : I => e.val.2.val
  have hi (e : I) : i e ∈ S := e.val.1.property
  have hj (e : I) : j e ∈ S := e.val.2.property
  choose P hp hb he using fun l : ↥S =>
    quotient_test hh hf (hv _ l.property).1 (hv _ l.property).2.1
  choose Q hq hQ hr using fun e : I =>
    quotient_test hh hf (hm _ (hj e) _ (hi e)) (hm _ (hi e) _ (hj e))
  obtain ⟨a,hP,ha⟩ := avoid_tests P hp
    (fun e a => accepts (Q e) a (u (i e)/u (j e))) (fun e =>
      high_accepts (hq e) (fun k m => ((hQ e k).2 m).trans hc) (hu.2 _ (hi e) _ (hj e) e.property))
  have hs : ∀ᶠ x in 𝓝 y, ∀ l ∈ S, value x (A l) ≠ 0 ∧ value x (B l) ≠ 0 := by
    apply (eventually_all_finset S).mpr
    intro l hl
    obtain ⟨_,_,h₁,h₂,_⟩ := hv l hl
    exact (((continuous_value _).tendsto _).eventually_ne h₁).and
      (((continuous_value _).tendsto _).eventually_ne h₂)
  have ht : ∀ᶠ x in 𝓝 y, ∀ e : I, eval₂ (value (fun l => (a l:ℝ)))
      (slope A B x (i e)/slope A B x (j e)) (Q e) ≠ 0 := by
    refine eventually_all.mpr fun e => nearby_value (ha e) ?_ ?_
    · simp_rw [quotient_eq]
      exact (continuous_value _).continuousAt.div (continuous_value _).continuousAt
        (by rw [map_mul]; exact mul_ne_zero (hv _ (hj e)).2.2.2.1 (hv _ (hi e)).2.2.1)
    rw [(hv _ (hi e)).2.2.2.2,(hv _ (hj e)).2.2.2.2,Rat.cast_div]
  obtain ⟨b,t,ht',x,⟨hx,hx'⟩,hz,hw⟩ := line_meets (nearby hd hn hy (hs.and ht)) a
  have hmem (l) : point a b t l ∈ ℚ⟮t⟯ :=
    add_mem (SubfieldClass.ratCast_mem _ _) (mul_mem (SubfieldClass.ratCast_mem _ _)
      (mem_adjoin_simple_self _ _))
  refine ⟨x,hz,fun l h => (hx l h).1,curve_vectors (D := size r d) (M := size r d) ht' x
    (hw.linear hd.pos hf _ hmem) A B (slope A B x) ?_ ?_⟩
  · intro l h
    exact ⟨rfl,div_ne_zero (hx _ h).2 (hx _ h).1,
      line_parametric (b := b) (hP ⟨l,h⟩) (fun k => (hb ⟨l,h⟩ k).1)
        (he ⟨l,h⟩ _ _ hw (hx l h).1)⟩
  intro l hl m hm hlt
  let e : I := ⟨(⟨l,hl⟩,⟨m,hm⟩),hlt⟩
  apply line_transcendental (b := b) ht' (hx' e)
  rw [quotient_eq]
  exact hr e _ _ hw (by rw [map_mul]; exact mul_ne_zero (hx _ hm).2 (hx _ hl).1)

end

/-! ## Encoding a finite list of product identities by one form -/
open scoped Classical

variable {r h : ℕ} {z m : ℝ} {S : Finset ℕ} {u : ℕ → ℚ} {A B : ℕ → Form r}

private def productForm (A B : ℕ → Form r) (f g : Fin h → ℕ) :=
  ∏ j, B (f j) * A (g j)

private theorem product_value {x : Fin r → ℝ} (ha : ∀ i ∈ S, value x (A i) ≠ 0)
    {f g : Fin h → ℕ} (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S) :
    value x (productForm A B f g) = value x (productForm A B g f) ↔
    (∏ j, slope A B x (f j)) = ∏ j, slope A B x (g j) := by
  simp only [productForm,map_prod,map_mul,prod_mul_distrib,slope,prod_div_distrib]
  rw [div_eq_div_iff (prod_ne_zero_iff.mpr fun j _ => ha _ (hf j))
    (prod_ne_zero_iff.mpr fun j _ => ha _ (hg j))]

private theorem weighted_product (b : Budget r h z) (hm : 1 ≤ m) {n : ℕ} (hn : n ≤ h)
    (f : Fin n → Form r) (hf : ∀ i, Small 2 (exp (2*b.T*m)) (f i)) :
    Small (n*2) (exp (3*n*b.T*m)) (∏ i, f i) := by
  induction n with
  | zero => simpa using (small_const (z := 1) (r := r) (A := 1) (by norm_num))
  | succ n ih =>
    have h₁ := ih (by omega) (fun j => f j.succ) (fun j => hf j.succ)
    rw [Fin.prod_univ_succ]
    refine ((hf 0).times h₁ hm).weaken (by omega) (exp_le_exp.mpr ?_)
    have he := (overhead_le (by omega : 2+n*2 ≤ 4*h+1)).trans b.rows
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

private def energyTerm (A B : ℕ → Form r) (p : (Fin h → ℕ) × (Fin h → ℕ)) :=
  (productForm A B p.1 p.2 - productForm A B p.2 p.1)^2

private theorem term_bound (b : Budget r h z) (hm : 1 ≤ m)
    (hp : ∀ i ∈ S, ∀ j ∈ S, Small 2 (exp (2*b.T*m)) (B i * A j))
    {f g : Fin h → ℕ} (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S) :
    Small (4*h+1) (exp ((b.T+2*(3*h*b.T+1))*m)) (energyTerm A B (f,g)) := by
  have h₁ := weighted_product b hm le_rfl _ (fun j => hp _ (hf j) _ (hg j))
  have h₂ := weighted_product b hm le_rfl _ (fun j => hp _ (hg j) _ (hf j))
  have h₃ := h₁.minus h₂ hm
  rw [max_self,max_self] at h₃
  rw [energyTerm,pow_two]
  refine (h₃.times h₃ hm).weaken (by omega) (exp_le_exp.mpr ?_)
  have he := (overhead_le (by omega : h*2+h*2 ≤ 4*h+1)).trans b.rows
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem identities (b : Budget r h z) (hh : 1 ≤ h) (hm : 1 ≤ m) (hs : (S.card:ℝ) ≤ exp (2*m))
    (hp : ∀ i ∈ S, ∀ j ∈ S, Small 2 (exp (2*b.T*m)) (B i * A j)) (y : Fin r → ℝ)
    (ha : ∀ i ∈ S, value y (A i) ≠ 0) (hu : ∀ i ∈ S, slope A B y i = u i) :
    ∃ F : Form r, (∀ x, 0 ≤ value x F) ∧ value y F = 0 ∧
      (∀ i, Small (4*h+1) (exp (b.T^4*m)) (MvPolynomial.pderiv i F)) ∧
      ∀ x, value x F = 0 → (∀ i ∈ S, value x (A i) ≠ 0) →
      ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
        (∏ j, u (f j)) = ∏ j, u (g j) →
          (∏ j, slope A B x (f j)) = ∏ j, slope A B x (g j) := by
  let T := Fintype.piFinset fun _ : Fin h => S
  let U := (T ×ˢ T).filter fun p => (∏ j, u (p.1 j)) = ∏ j, u (p.2 j)
  have hc : (U.card:ℝ) ≤ exp (4*h*m) := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    simp only [T,card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow]
    rw [show 4*h*m = h*(2*m)+h*(2*m) by ring,exp_add,exp_natCast_mul]
    gcongr
  have hb : Small (4*h+1) (exp ((4*h+(b.T+2*(3*h*b.T+1)))*m))
      (∑ p ∈ U, energyTerm A B p) := by
    refine small_sum hc ?_
    rintro ⟨f,g⟩ he
    simp only [U,T,mem_filter,mem_product,Fintype.mem_piFinset] at he
    exact term_bound b hm hp he.1.1 he.1.2
  have hi (x) (p : (Fin h → ℕ) × (Fin h → ℕ)) (_ : p ∈ U) :
      0 ≤ value x (energyTerm A B p) := by rw [energyTerm,map_pow]; exact sq_nonneg _
  refine ⟨_,fun x => ?_,?_,fun i => (gradient hm hb i).weaken le_rfl ?_,?_⟩
  · rw [map_sum]; exact sum_nonneg (hi x)
  · rw [map_sum]
    apply sum_eq_zero
    rintro ⟨f,g⟩ he
    simp only [U,T,mem_filter,mem_product,Fintype.mem_piFinset] at he
    obtain ⟨⟨hf,hg⟩,he⟩ := he
    rw [energyTerm,map_pow,map_sub]
    apply sq_eq_zero_iff.mpr
    apply sub_eq_zero.mpr
    apply (product_value ha hf hg).mpr
    simp_rw [hu _ (hf _),hu _ (hg _)]
    exact_mod_cast he
  · apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have ht := b.large hh
    have h₁ := b.base
    have h₂ := pow_le_pow_right₀ (by linarith : 1 ≤ b.T) (by decide : 2 ≤ 4)
    push_cast
    nlinarith
  intro x hx ha f g hf hg he
  rw [map_sum,sum_eq_zero_iff_of_nonneg (hi x)] at hx
  have hv := hx (f,g) (by simp [U,T,hf,hg,he])
  rw [energyTerm,map_pow,sq_eq_zero_iff,map_sub,sub_eq_zero] at hv
  exact (product_value ha hf hg).mp hv

end Erdos125.Elimination

namespace Erdos125

/-! ## The uniform bound for separated starts -/
open Elimination Finset Real

theorem curve_code : CurveCode := by
  refine ⟨100,le_rfl,?_⟩
  intro z m r h hz hm hh hr S hs u hp hu
  obtain ⟨b⟩ := budget hh hz hr
  obtain ⟨y,A,B,hv⟩ := hp
  have ht := b.large hh
  have ht₀ : 0 ≤ b.T := by linarith
  have hm₁ : (1:ℝ) ≤ m := by linarith
  have hab (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      Small 2 (exp (2*b.T*m)) (B i * A j) := by
    refine (((hv i hi).2.1).times (hv j hj).1 hm₁).weaken le_rfl (exp_le_exp.mpr ?_)
    have he := (overhead_le (by omega : 1+1 ≤ 4*h+1)).trans b.rows
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ha (i) (hi : i ∈ S) := (hv i hi).2.2.1.ne'
  have he (i) (hi : i ∈ S) : slope A B y i = u i := (hv i hi).2.2.2.2.symm
  obtain ⟨F,hn,hy,hf,hid⟩ := identities b hh hm₁ hs hab y ha he
  have hd : Odd (4*h+1) := ⟨2*h,by omega⟩
  have hb : 2*b.T ≤ b.T^4 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ b.T) (by decide : 2 ≤ 4)]
  have h₁ : exp (6*(m:ℝ)) ≤ exp (b.T^4*m) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨x,hx,hxa,k,v,hi,hw,hsum⟩ := curve_point hd hn hy
    (one_le_exp (by positivity)) hf (b.height hh hm₁) hu
    (fun i h => ⟨(hv i h).1.weaken (by omega) h₁,(hv i h).2.1.weaken (by omega) h₁,ha i h,
      (hv i h).2.2.2.1.ne',he i h⟩)
    (fun i hi j hj => (hab i hi j hj).weaken (by omega)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (by positivity))))
  exact ⟨k,v,hi,fun i h' => (hw i h').trans (exp_le_exp.mpr (b.width hh)),
    fun f g h₁ h₂ e => hsum h f g h₁ h₂ (hid x hx hxa f g h₁ h₂ e)⟩

theorem translated_count : WindowCount := window_count short_count curve_code.separated.count

end Erdos125
