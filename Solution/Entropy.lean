module

public import Solution.Restart

/-! # Entropy of a sum of independent samples -/

@[expose] public section
noncomputable section
namespace Erdos125.Scan
open Finset Real

/-! ## Information from finite weighted samples -/

section
open scoped Classical

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ u, 0 < p u
  total : ∑ u, p u = 1

namespace Law
variable {Ω α β : Type} [Fintype Ω] (μ : Law Ω)

def mass (X : Ω → α) (a : α) := ∑ u with X u = a, μ.p u
def info (X : Ω → α) (u : Ω) := -log (μ.mass X (X u))
def bits (X : Ω → α) := ∑ u, μ.p u * μ.info X u

theorem mass_pos (X : Ω → α) (u : Ω) : 0 < μ.mass X (X u) :=
  (μ.pos u).trans_le (single_le_sum (f := μ.p) (fun v _ => (μ.pos v).le)
    (mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem mass_total (X : Ω → α) :
    ∑ a ∈ univ.image X, μ.mass X a = 1 :=
  (sum_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem X hu) μ.p).trans μ.total

theorem kraft (X : Ω → α) : Kraft univ X (μ.info X) := by
  intro T _ hi
  simp only [info,neg_neg,exp_log (μ.mass_pos _ _)]
  rw [← sum_image (f := μ.mass X) hi]
  refine (sum_le_sum_of_subset_of_nonneg (image_mono X (subset_univ T)) ?_).trans_eq (μ.mass_total X)
  exact fun _ _ _ => sum_nonneg fun u _ => (μ.pos u).le

theorem gibbs {f : Ω → ℝ} (h : ∑ u, μ.p u * exp (f u) ≤ 1) :
    ∑ u, μ.p u * f u ≤ 0 := by
  have he := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (add_one_le_exp (f u)) (μ.pos u).le
  simp only [mul_add,mul_one,sum_add_distrib,μ.total] at he
  linarith

theorem bound {X : Ω → α} {c : Ω → ℝ} (h : Kraft univ X c) :
    μ.bits X ≤ ∑ u, μ.p u * c u := by
  suffices he : ∑ u, μ.p u * exp (μ.info X u - c u) ≤ 1 by
    have ht := μ.gibbs he
    simp only [mul_sub,sum_sub_distrib] at ht
    exact sub_nonpos.mp ht
  obtain ⟨w,hw,hh⟩ := h.reps (Subset.refl _)
  rw [← sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem X hu :
    ∀ u ∈ univ, X u ∈ univ.image X)]
  refine (sum_le_sum ?_).trans hw
  intro a ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp ha
  have hp := μ.mass_pos X v
  calc
    _ ≤ ∑ u with X u = X v, μ.p u * ((μ.mass X (X v))⁻¹ * w (X v)) := by
      refine sum_le_sum fun u hu => ?_
      rw [info,(mem_filter.mp hu).2,sub_eq_add_neg,exp_add,exp_neg,exp_log hp]
      have he := hh u (mem_univ _)
      rw [(mem_filter.mp hu).2] at he
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (μ.pos _).le
    _ = _ := by
      rw [← sum_mul,← mul_assoc]
      exact congrArg (· * w (X v)) (mul_inv_cancel₀ hp.ne') |>.trans (one_mul _)

theorem bits_fixed {X : Ω → α} (h : Fixed univ X) : μ.bits X = 0 := by
  have he (u) : μ.mass X (X u) = 1 := by
    have : univ.filter (fun v => X v = X u) = univ :=
      filter_true_of_mem (fun v hv => h _ hv u (mem_univ _))
    rw [mass,this,μ.total]
  simp [bits,info,he]

theorem bits_inj {X : Ω → α} (h : Function.Injective X) :
    μ.bits X = ∑ u, μ.p u * -log (μ.p u) := by
  have he (u) : μ.mass X (X u) = μ.p u := by simp [mass,h.eq_iff,sum_filter]
  simp only [bits,info,he]

theorem mean_const (a : ℝ) : (∑ u, μ.p u * a) = a := by rw [← sum_mul,μ.total,one_mul]

theorem mean_le {c : Ω → ℝ} {a : ℝ} (h : ∀ u, c u ≤ a) :
    ∑ u, μ.p u * c u ≤ a := (sum_le_sum fun u _ =>
  mul_le_mul_of_nonneg_left (h u) (μ.pos u).le).trans_eq (μ.mean_const _)

theorem conditional {X : Ω → α} {Y : Ω → β} {c : Ω → ℝ}
    (h : ∀ T : Finset Ω, Fixed T X → Kraft T Y c) :
    μ.bits Y ≤ μ.bits X + ∑ u, μ.p u * c u := by
  have he := μ.bound ((μ.kraft X).bind (fun T _ => h T))
  simpa only [mul_add,sum_add_distrib,bits] using he

theorem info_mono {X : Ω → α} {Y : Ω → β} (h : ∀ u v, Y u = Y v → X u = X v) (u : Ω) :
    μ.info X u ≤ μ.info Y u := by
  refine neg_le_neg (log_le_log (μ.mass_pos Y u) (sum_le_sum_of_subset_of_nonneg ?_
    (fun v _ _ => (μ.pos v).le)))
  exact fun v hv => mem_filter.mpr ⟨mem_univ _,h _ _ (mem_filter.mp hv).2⟩

theorem bits_mono {X : Ω → α} {Y : Ω → β} (h : ∀ u v, Y u = Y v → X u = X v) :
    μ.bits X ≤ μ.bits Y :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (μ.info_mono h u) (μ.pos u).le

end Law

end

/-! ## Independent samples and exponential weights -/

section
open scoped Classical

variable {Ω : Type} [Fintype Ω] {k s : ℕ}

namespace Law
variable (μ : Law Ω)

def copies (k : ℕ) : Law (Fin k → Ω) where
  p a := ∏ j, μ.p (a j)
  pos a := prod_pos fun _ _ => μ.pos _
  total := by rw [← Fintype.prod_sum (fun _ : Fin k => μ.p)]; simp [μ.total]

theorem independent (f : Fin k → Ω → ℝ) :
    ∑ a, (μ.copies k).p a * ∏ i, f i (a i) = ∏ i, ∑ u, μ.p u * f i u := by
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,copies]

theorem marginal (i : Fin k) (f : Ω → ℝ) :
    ∑ a, (μ.copies k).p a * f (a i) = ∑ u, μ.p u * f u := by
  have h := μ.independent (fun j : Fin k => if j = i then f else fun _ => 1)
  rw [prod_eq_single i] at h
  · simpa [ite_apply] using h
  · intro j _ hj
    simp [hj,μ.total]
  simp

theorem pair {i j : Fin k} (hij : i ≠ j) (f : Ω → ℝ) :
    ∑ a, (μ.copies k).p a * (f (a i)*f (a j)) = (∑ u, μ.p u * f u)^2 := by
  have h := μ.independent (fun l : Fin k => fun u =>
    (if l = i then f u else 1) * (if l = j then f u else 1))
  have he (l : Fin k) : (∑ u, μ.p u *
      ((if l = i then f u else 1) * (if l = j then f u else 1))) =
      (if l = i then ∑ u, μ.p u * f u else 1) *
      (if l = j then ∑ u, μ.p u * f u else 1) := by
    split_ifs <;> simp_all only [mul_one,one_mul,μ.total]
    exact False.elim (by grind)
  simpa only [he,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,pow_two] using h

theorem aggregate (k : ℕ) (f : Ω → ℝ) :
    (∑ a, (μ.copies k).p a * (∑ i, f (a i))) = (k:ℝ) * ∑ u, μ.p u * f u := by
  simp only [mul_sum]
  rw [sum_comm]
  simp [μ.marginal,← mul_sum]

theorem exp_mean {f : Ω → ℝ} {d : ℝ} (h : ∑ u, μ.p u * exp (f u) ≤ exp d) :
    ∑ u, μ.p u * f u ≤ d := by
  have he : ∑ u, μ.p u * exp (f u - d) ≤ 1 := by
    simp only [exp_sub,← mul_div_assoc,← sum_div]
    exact (div_le_one (exp_pos _)).mpr h
  have ht := μ.gibbs he
  simp only [mul_sub,sum_sub_distrib,μ.mean_const] at ht
  exact sub_nonpos.mp ht

theorem copies_cost (f : Ω → ℝ) (k : ℕ) :
    ∑ a, (μ.copies k).p a * exp (∑ i, f (a i)) = (∑ u, μ.p u * exp (f u))^k := by
  simp only [exp_sum]
  simpa using μ.independent (fun _ : Fin k => fun u => exp (f u))

theorem variable_cost {α : Type} [DecidableEq α] (X : Ω → α) (F : α → Ω → ℝ) {a b : ℝ}
    (hc : ((univ.image X).card:ℝ) ≤ exp a)
    (hf : ∀ i ∈ univ.image X, ∑ u, μ.p u * exp (F i u) ≤ exp b) :
    ∑ u, μ.p u * F (X u) u ≤ a+b := by
  apply μ.exp_mean
  rw [← sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem X hu :
    ∀ u ∈ univ, X u ∈ univ.image X),exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (exp_pos b).le)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  refine le_trans ?_ (hf i hi)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun u => X u = i) univ)
    (fun u _ _ => mul_nonneg (μ.pos u).le (exp_pos _).le))
  exact sum_le_sum fun u hu => by rw [(mem_filter.mp hu).2]

end Law

def load (s : ℕ) (V : Finset ℕ) (x : ℝ) := ∑ t ∈ V, toll s x t

def input (x : Ω → ℝ) (a : Fin k → Ω) := ∑ i, x (a i)

theorem load_nn (s V x) : 0 ≤ load s V x := sum_nonneg fun _ _ => toll_nn ..

theorem load_mono {V W : Finset ℕ} (h : V ⊆ W) (s x) : load s V x ≤ load s W x :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => toll_nn ..)

omit [Fintype Ω] in
theorem load_input (x : Ω → ℝ) (a : Fin k → Ω) (s V) :
    load s V (input x a) ≤ ∑ i, load s V (x (a i)) := by
  unfold load input
  rw [sum_comm (s := univ)]
  exact sum_le_sum fun t _ => toll_sum s t _ _

end

/-! ## A code for a sum which charges only newly visited sites -/

section
open scoped Classical

variable {A C δ R : ℝ} {H n s k : ℕ} {V : Finset ℕ} {S : Finset ℝ}

theorem WordBound.local_code (h : WordBound A) {a n : ℕ}
    (ha : a ≤ n) (h₀ : Fixed S (tag a)) (s : ℕ) :
    Kraft S (tag n) (fun x => A*(level (n-a)+1) + A*load s (Ico a n) x) := by
  have hf : Fixed (S.image (tern a)) (tag 0) := by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    simpa [tag,tern] using h₀ x hx y hy
  have hk := (h _ hf (s+a) (n-a)).of_map (tern a)
    (fun _ hu => mem_image_of_mem (tern a) hu : ∀ u ∈ S, tern a u ∈ S.image (tern a))
  have he : tag (n-a) ∘ tern a = tag n := by
    ext x
    simp [Function.comp,tag,tern,mul_assoc,← pow_add,Nat.add_sub_of_le ha]
  rw [he] at hk
  simp only [load,sum_Ico_eq_sum_range,toll_shift]
  exact hk

def localCost (s H : ℕ) (A : ℝ) (V : Finset ℕ) (x : ℝ) (t : ℕ) :=
  if t ∈ V then 2*(H:ℝ)+3 else A*toll s x t

theorem local_nn (ha : 1 ≤ A) (s H V x t) : 0 ≤ localCost s H A V x t := by
  unfold localCost
  split
  · positivity
  exact mul_nonneg (zero_le_one.trans ha) (toll_nn ..)

theorem block (hw : WordBound A) (ha : 1 ≤ A) (s H V) :
    BlockCode H (A*(level H+1)) (localCost s H A V) := by
  intro n T ht
  have ha₀ := zero_le_one.trans ha
  by_cases he : ∃ t ∈ lastBlock H n, t ∈ V
  · obtain ⟨t,ht',he⟩ := he
    refine (extend_tag (Nat.sub_le n H) ht).weaken (Subset.refl _) ?_
    intro x _
    have h := single_le_sum (f := localCost s H A V x) (fun t _ => local_nn ha _ _ _ _ _) ht'
    rw [localCost,ite_eq_left he] at h
    have hn : (↑(n-(n-H):ℕ):ℝ) ≤ H := by exact_mod_cast (show n-(n-H) ≤ H by omega)
    linarith [show 0 ≤ A*(level H+1) by positivity]
  push Not at he
  refine (hw.local_code (Nat.sub_le n H) ht s).weaken (Subset.refl _) ?_
  intro x _
  have h : (level (n-(n-H)):ℝ) ≤ level H := Nat.cast_le.mpr (level_mono (by omega))
  refine add_le_add (by gcongr) (le_of_eq ?_)
  rw [load,mul_sum]
  exact sum_congr rfl fun t ht' => by rw [localCost,ite_eq_right (he _ ht')]

theorem local_sum (s H A V W x) :
    ∑ t ∈ W, localCost s H A V x t ≤
      V.card * (2*(H:ℝ)+3) + A*load s (W \ V) x := by
  rw [← sum_inter_add_sum_sdiff W V]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (sum_congr rfl (g := fun _ => 2*(H:ℝ)+3)
      (fun t ht => by rw [localCost,ite_eq_left (mem_inter.mp ht).2])).le.trans ?_
    rw [sum_const,nsmul_eq_mul]
    gcongr
    exact inter_subset_right
  rw [load,mul_sum]
  exact sum_congr rfl fun t ht => by rw [localCost,ite_eq_right (mem_sdiff.mp ht).2]

structure Plan (s n H k : ℕ) (C δ R : ℝ) (V : Finset ℕ) : Prop where
  code : Budget δ C H
  large : 1 ≤ C
  tol : 0 < δ
  small : δ ≤ 1
  pos : 1 ≤ R
  copies : 1 ≤ k
  room : C*(level n+1) + level H + 10 ≤ δ*R
  old : (V.card:ℝ)*(2*H+3) ≤ δ*k*R

def fresh (s H n : ℕ) (V : Finset ℕ) (x : ℝ) :=
  slots H n (scan s H n x) \ V

namespace Plan

theorem enough (h : Plan s n H k C δ R V) : δ*R ≤ δ*k*R :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h.tol.le
    (by exact_mod_cast h.copies)) (zero_le_one.trans h.pos)

theorem bounds (h : Plan s n H k C δ R V) {x : ℝ}
    (hx : load s (range n) x ≤ 100*k*R) :
    C*(level n+1) + level H + δ*fee s n (scan s H n x) ≤ 1601*δ*k*R := by
  have hf := (traced s H n x).fee_le.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  linarith only [h.enough,h.room,mul_le_mul_of_nonneg_left hf h.tol.le]

theorem sum_code (h : Plan s n H k C δ R V) (hw : WordBound A) (ha : 1 ≤ A)
    (h₀ : ∀ x ∈ S, 0 ≤ x ∧ x ≤ k) (hx : ∀ x ∈ S, load s (range n) x ≤ 100*k*R) :
    Kraft S (tag n) (fun x => (2+1601*(2*A+8))*δ*k*R + A*load s (fresh s H n V x) x) := by
  have hhead : Kraft S (tag 0) (fun _ => δ*k*R) := by
    apply kraft_card
    intro T ht hi
    have hu : T.card ≤ k+2 := tag_card (fun x hu y hv => by
      obtain ⟨h₁,h₂⟩ := h₀ _ (ht hu)
      obtain ⟨h₃,h₄⟩ := h₀ _ (ht hv)
      rw [pow_zero,mul_one]
      exact abs_le.mpr (by constructor <;> linarith)) hi
    have hC := h.large
    have hr : 3 ≤ δ*R := by
      linarith [h.room,Nat.cast_nonneg (α := ℝ) (level H),
        mul_nonneg (zero_le_one.trans hC) (by positivity : 0 ≤ (level n:ℝ)+1)]
    refine (Nat.cast_le.mpr hu).trans ?_
    push_cast
    linarith [add_one_le_exp (δ*k*R),show (1:ℝ) ≤ k by exact_mod_cast h.copies,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) k)]
  have hl : A*(level H+1)+8 ≤ (2*A+8)*level H := by
    nlinarith [show (1:ℝ) ≤ level H by exact_mod_cast h.code.2.1]
  refine (hhead.bind (fun T _ ht => scan_code h.code (block hw ha s H V)
    (by linarith : 1 ≤ 2*A+8) hl ht s n)).weaken (Subset.refl _) ?_
  intro x ht
  unfold fresh
  linarith only [local_sum s H A V (slots H n (scan s H n x)) x,h.old,
    mul_le_mul_of_nonneg_left (h.bounds (hx _ ht)) (by linarith : 0 ≤ 2*A+8)]

end Plan

end

/-! ## Selecting a law by a bounded increase in a partition sum

Enlarge the set of paid sites whenever the partition sum increases by
a factor exp(δR). The total cost cap bounds the number of enlargements
independently of the family. At the stopping time, the same ratio
controls the exponential moment of every new set of sites.
-/

section
open scoped Classical

variable {Ω : Type} [Fintype Ω] {s n H k : ℕ} {R δ C : ℝ}
  {V : Finset ℕ} {x : Ω → ℝ}

structure Family (s n : ℕ) (R : ℝ) (x : Ω → ℝ) : Prop where
  pos : 1 ≤ R
  many : exp (R/2) ≤ Fintype.card Ω
  inj : Function.Injective (tag n ∘ x)
  unit : ∀ u, x u ∈ Set.Icc (0:ℝ) 1
  cap : ∀ u, load s (range n) (x u) ≤ 100*R

def score (s : ℕ) (x : Ω → ℝ) (V : Finset ℕ) :=
  ∑ u, exp (load s V (x u)/1000)

def Stable (s n H k : ℕ) (δ R : ℝ) (x : Ω → ℝ) (V : Finset ℕ) :=
  ∀ W ⊆ range n, (W.card:ℝ) ≤ 1602*H*k*R →
    score s x (V ∪ W) ≤ exp (δ*R)*score s x V

theorem Family.lower (h : Family s n R x) (V : Finset ℕ) :
    exp (R/2) ≤ score s x V := by
  refine h.many.trans ?_
  simpa [score] using sum_le_sum (s := univ) fun u (_ : u ∈ univ) =>
    one_le_exp (div_nonneg (load_nn s V (x u)) (by norm_num : (0:ℝ) ≤ 1000))

theorem Family.upper (h : Family s n R x) (hv : V ⊆ range n) :
    score s x V ≤ exp (R/10)*Fintype.card Ω := by
  have he (u : Ω) : exp (load s V (x u)/1000) ≤ exp (R/10) :=
    exp_le_exp.mpr (by linarith [(load_mono hv s _).trans (h.cap u)])
  simpa [score,mul_comm] using sum_le_sum (s := univ) fun u _ => he u

private def copiesAt (δ L : ℝ) (H : ℕ) := ⌈L*(2*H+3)/δ⌉₊ + 1

private def allowance (δ : ℝ) (H : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => allowance δ H i + 1602*H*copiesAt δ (allowance δ H i) H

theorem choose_sites (hd : 0 < δ) (H : ℕ) :
    ∃ B : ℕ, ∀ {Ω : Type} [Fintype Ω] {s n R} {x : Ω → ℝ}, Family s n R x →
      ∃ k, 1 ≤ k ∧ k ≤ B ∧ ∃ V ⊆ range n, (V.card:ℝ)*(2*H+3) ≤ δ*k*R ∧
        Stable s n H k δ R x V := by
  let N := ⌈1/δ⌉₊
  let K := fun i => copiesAt δ (allowance δ H i) H
  refine ⟨(range (N+1)).sup K,?_⟩
  intro Ω _ s n R x h
  have hr : 0 < R := by linarith [h.pos]
  by_contra hn
  have grow (i) (hi : i ≤ N) : ∃ V ⊆ range n,
      (V.card:ℝ) ≤ allowance δ H i * R ∧ exp (i*δ*R) * Fintype.card Ω ≤ score s x V := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,by simp [allowance],by simp [score,load]⟩
    | succ i ih =>
      obtain ⟨V,hv,hc,hg⟩ := ih (by omega)
      have hk : allowance δ H i * (2*H+3) ≤ (K i:ℝ)*δ := by
        apply (div_le_iff₀ hd).mp
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      have he : ¬ Stable s n H (K i) δ R x V := by
        refine fun hs => hn ⟨K i,Nat.succ_pos _,le_sup (f := K) (mem_range.mpr (by omega)),
          V,hv,?_,hs⟩
        linarith only [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2*H+3),
          mul_le_mul_of_nonneg_right hk hr.le]
      unfold Stable at he
      push Not at he
      obtain ⟨W,hw,hw',hh⟩ := he
      refine ⟨V ∪ W,union_subset hv hw,?_,?_⟩
      · have hu := Nat.cast_le (α := ℝ) |>.mpr (card_union_le V W)
        rw [Nat.cast_add] at hu
        rw [allowance]
        unfold K at hw'
        linarith
      rw [Nat.cast_succ,show ((i:ℝ)+1)*δ*R = δ*R+i*δ*R by ring,exp_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans hh.le
  obtain ⟨V,hv,_,he⟩ := grow N le_rfl
  have hc := (exp_pos _).trans_le h.many
  have ht := exp_le_exp.mp (le_of_mul_le_mul_right (he.trans (h.upper hv)) hc)
  have hk := (div_le_iff₀ hd).mp (show 1/δ ≤ (N:ℝ) from Nat.le_ceil _)
  linarith [mul_le_mul_of_nonneg_right hk hr.le]

namespace Family

def law (h : Family s n R x) (V : Finset ℕ) : Law Ω where
  p u := exp (load s V (x u)/1000) / score s x V
  pos _ := div_pos (exp_pos _) ((exp_pos _).trans_le (h.lower V))
  total := by rw [← sum_div]; exact div_self ((exp_pos _).trans_le (h.lower V)).ne'

theorem retained (h : Family s n R x) (hv : V ⊆ range n) :
    R/4 ≤ (h.law V).bits (tag n ∘ x) := by
  rw [Law.bits_inj _ h.inj,← (h.law V).mean_const (R/4)]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ((h.law V).pos u).le
  have hs := log_le_log (exp_pos _) (h.lower V)
  rw [log_exp] at hs
  change _ ≤ -log (_ / score s x V)
  rw [log_div (exp_pos _).ne' ((exp_pos _).trans_le (h.lower V)).ne',log_exp]
  linarith [(load_mono hv s _).trans (h.cap u),h.pos]

theorem gain (h : Family s n R x) (hst : Stable s n H k δ R x V)
    {W : Finset ℕ} (hw : W ⊆ range n) (hc : (W.card:ℝ) ≤ 1602*H*k*R) :
    ∑ u, (h.law V).p u * exp (load s (W \ V) (x u)/1000) ≤ exp (δ*R) := by
  have he (y : ℝ) : load s (V ∪ W) y = load s V y + load s (W \ V) y := by
    rw [load,load,load,← sum_union disjoint_sdiff,union_sdiff_self_eq_union]
  have ht := hst W hw hc
  simp only [law,div_mul_eq_mul_div,← sum_div,← exp_add,← add_div,← he]
  exact (div_le_iff₀ ((exp_pos _).trans_le (h.lower V))).mpr ht

end Family

end

/-! ## A high-entropy law with low entropy per summand -/
open scoped Classical

variable {Ω : Type} [Fintype Ω] {s n H k : ℕ} {R δ C A : ℝ}
  {V : Finset ℕ} {x : Ω → ℝ}

namespace Family

theorem load_bound (h : Family s n R x) (a : Fin k → Ω) :
    load s (range n) (input x a) ≤ 100*k*R := by
  refine (load_input ..).trans ((sum_le_sum (fun i _ => h.cap (a i))).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem new_cost (h : Family s n R x) (hp : Plan s n H k C δ R V)
    (hst : Stable s n H k δ R x V) :
    let μ := (h.law V).copies k
    ∑ a, μ.p a * load s (fresh s H n V (input x a)) (input x a) ≤ 1602000*δ*k*R := by
  intro μ
  let X : (Fin k → Ω) → List ℕ := scan s H n ∘ input x
  let F := fun l (a : Fin k → Ω) => ∑ i : Fin k, load s (slots H n l \ V) (x (a i))/1000
  have hb (a : Fin k → Ω) : C*(level n+1)+level H + δ*fee s n (X a) ≤ 1601*δ*k*R :=
    hp.bounds (h.load_bound a)
  have hc : ((univ.image X).card:ℝ) ≤ exp (1601*δ*k*R) := by
    have hw := hp.code.2.2 s n (univ.image X) (by
      intro l hl
      obtain ⟨u,_,rfl⟩ := mem_image.mp hl
      exact (traced ..).fits)
    have ht : ((univ.image X).card:ℝ) * exp (C*(level n+1)-1601*δ*k*R) ≤ exp (C*(level n+1)) := by
      rw [← nsmul_eq_mul,← sum_const]
      refine (sum_le_sum ?_).trans hw
      intro l hl
      obtain ⟨a,_,rfl⟩ := mem_image.mp hl
      exact exp_le_exp.mpr (by linarith only [hb a,Nat.cast_nonneg (α := ℝ) (level H),
        show 0 ≤ (level H:ℝ)*(X a).length by positivity])
    apply le_of_mul_le_mul_right _ (exp_pos (C*(level n+1)-1601*δ*k*R))
    rwa [← exp_add,add_sub_cancel]
  have hf (l) (hl : l ∈ univ.image X) : ∑ a, μ.p a * exp (F l a) ≤ exp (k*(δ*R)) := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    have ht : Fits H n (X a) := (traced ..).fits
    have hu := hp.code.length ht s
    have hr := hp.pos
    have hk := hp.copies
    have h₁ : ((X a).length:ℝ)+1 ≤ 1602*k*R := by
      have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h₃ := mul_le_mul_of_nonneg_right hp.small (by positivity : 0 ≤ (k:ℝ)*R)
      have h₄ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hp.code.2.1 : (1:ℝ) ≤ level H) (Nat.cast_nonneg (α := ℝ) (X a).length)
      nlinarith only [one_le_mul_of_one_le_of_one_le h₂ hr,h₃,h₄,hb a,hu,
        Nat.cast_nonneg (α := ℝ) (level H)]
    have hs : ((slots H n (X a)).card:ℝ) ≤ 1602*H*k*R := by
      have hh := Nat.cast_le (α := ℝ) |>.mpr (slots_size H n (X a))
      push_cast at hh
      linarith only [hh,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) H)]
    unfold F μ
    rw [Law.copies_cost (f := fun u => load s (slots H n (X a) \ V) (x u)/1000),exp_natCast_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => mul_nonneg ((h.law V).pos _).le
      (exp_pos _).le) (h.gain hst ht.inside hs) _
  have he := μ.variable_cost X F hc hf
  refine le_trans ?_ (show 1000*(∑ a, μ.p a * F (X a) a) ≤ 1602000*δ*k*R by linarith only [he])
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (μ.pos a).le
  unfold F
  rw [← sum_div,mul_div_cancel₀ _ (by norm_num : (1000:ℝ) ≠ 0)]
  exact load_input ..

theorem low (h : Family s n R x) (hp : Plan s n H k C δ R V)
    (hst : Stable s n H k δ R x V) (hw : WordBound A) (ha : 1 ≤ A) :
    ((h.law V).copies k).bits (tag n ∘ input x) ≤
      (2+1601*(2*A+8)+A*1602000)*δ*k*R := by
  let X : (Fin k → Ω) → ℝ := input x
  let μ := (h.law V).copies k
  have hh := hp.sum_code (S := univ.image X) hw ha (by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    refine ⟨sum_nonneg fun i _ => (h.unit (a i)).1,?_⟩
    simpa [X,input] using sum_le_sum (s := univ) fun i _ => (h.unit (a i)).2)
    (by rintro y hy; obtain ⟨a,_,rfl⟩ := mem_image.mp hy; exact h.load_bound a)
  refine (μ.bound (hh.of_map X (fun _ hu => mem_image_of_mem X hu))).trans ?_
  simp only [Function.comp_apply,mul_add (μ.p _),sum_add_distrib,μ.mean_const,
    mul_left_comm (μ.p _) A,← mul_sum]
  have hn := h.new_cost hp hst
  change _ + A * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hn (zero_le_one.trans ha)]

end Family

theorem small_sum (wc : WindowCount) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℕ) (M : ℝ), 1 ≤ M ∧
      ∀ {Ω : Type} [Fintype Ω] {s n R} {x : Ω → ℝ}, Family s n R x →
        M*(level n+1) ≤ R → ∃ k, 1 ≤ k ∧ k ≤ B ∧ ∃ μ : Law Ω,
          R/4 ≤ μ.bits (tag n ∘ x) ∧ (μ.copies k).bits (tag n ∘ input x) ≤ ε*k*R := by
  obtain ⟨A,ha,hw⟩ := word_bound wc
  let U := 2+1601*(2*A+8)+A*1602000
  have hu : 0 < U := by unfold U; positivity
  let δ := min 1 (ε/U)
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := min_le_left ..
  obtain ⟨H,C,hC,hc⟩ := budget wc hd
  obtain ⟨B,hb⟩ := choose_sites hd H
  refine ⟨B,(C+level H+10)/δ,?_,?_⟩
  · rw [le_div_iff₀ hd]
    linarith [Nat.cast_nonneg (α := ℝ) (level H)]
  intro Ω _ s n R x h hr
  obtain ⟨k,hk,hB,V,hv,ho,hst⟩ := hb h
  have hp : Plan s n H k C δ R V := by
    refine ⟨hc,hC,hd,hd₁,h.pos,hk,?_,ho⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hr
    nlinarith [Nat.cast_nonneg (α := ℝ) (level H),Nat.cast_nonneg (α := ℝ) (level n)]
  refine ⟨k,hk,hB,h.law V,h.retained hv,(h.low hp hst hw ha).trans ?_⟩
  have ht : U*δ ≤ ε := (le_div_iff₀' hu).mp (min_le_right ..)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (zero_le_one.trans h.pos)

end Erdos125.Scan
