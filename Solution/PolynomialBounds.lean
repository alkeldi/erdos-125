module

public import Solution.Elimination
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Height bounds and localization -/

@[expose] public section
noncomputable section
namespace Erdos125.RootBound

/-! ## Turning bounds on integer polynomials into height and gap bounds -/
open Polynomial Real NumberField IntermediateField
open scoped NNReal

variable {H x y : ℝ} {D : ℕ} {K : Type} [Field K] [NumberField K]

private theorem cauchy {p : ℤ[X]} (hp : p ≠ 0) (hc : ∀ i, |(p.coeff i:ℝ)| ≤ H)
    {z : ℂ} (he : aeval z p = 0) : ‖z‖ < H+1 := by
  let f := algebraMap ℤ ℂ
  have hf : Function.Injective f := Int.cast_injective
  have hr : (p.map f).IsRoot z := by rw [IsRoot.def,eval_map]; exact he
  have hl : 1 ≤ ‖(p.map f).leadingCoeff‖₊ := by
    rw [leadingCoeff_map_of_injective hf]
    change (1:ℝ) ≤ ‖(p.leadingCoeff:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  let h : ℝ≥0 := ⟨H,(abs_nonneg _).trans (hc 0)⟩
  change ‖z‖₊ < h+1
  apply (hr.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff hf).mpr hp)).trans_le
  apply add_le_add_left
  refine (div_le_self bot_le hl).trans (Finset.sup_le fun i _ => ?_)
  rw [coeff_map]
  exact (show ‖(p.coeff i:ℂ)‖ ≤ H by rw [Complex.norm_intCast]; exact hc i)

theorem gap (h : RootBound D H x) (hx : 0 < x) : 1 < (H+1)*x := by
  obtain ⟨p,hp,_,hc,he⟩ := h
  let := invertibleOfNonzero hx.ne'
  have h₁ : aeval x⁻¹ p.reverse = 0 := by
    rw [aeval_def,← invOf_eq_inv,eval₂_reverse_eq_zero_iff]
    exact he
  have h₂ : aeval (Complex.ofRealHom.toIntAlgHom x⁻¹) p.reverse = 0 := by
    rw [aeval_algHom_apply,h₁,map_zero]
  have hh := cauchy (mt reverse_eq_zero.mp hp) (fun i => by rw [coeff_reverse]; exact hc _) h₂
  change ‖((x⁻¹:ℝ):ℂ)‖ < H+1 at hh
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),← one_div,
    div_lt_iff₀ hx] at hh

private theorem clear (φ : K →ₐ[ℚ] ℝ) {u : K} (h : RootBound D H (φ u)) :
    ∃ m : ℤ, m ≠ 0 ∧ |(m:ℝ)| ≤ H ∧ IsIntegral ℤ ((m:K)*u) ∧ house u ≤ H+1 := by
  obtain ⟨p,hp,_,hc,he⟩ := h
  have hu : aeval u p = 0 := by
    apply φ.injective
    rw [map_zero]
    exact (aeval_algHom_apply φ.toRingHom.toIntAlgHom u p).symm.trans he
  have hi := isIntegral_leadingCoeff_smul p u hu
  rw [zsmul_eq_mul] at hi
  refine ⟨p.leadingCoeff,leadingCoeff_ne_zero.mpr hp,hc _,hi,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by linarith [hc 0,abs_nonneg (p.coeff 0:ℝ)] :
    0 ≤ H+1)).mpr
  intro σ
  exact (cauchy hp hc ((aeval_algHom_apply σ.toIntAlgHom u p).trans
    (by rw [hu,map_zero]))).le

private theorem degree (h : RootBound D H x) :
    IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ ≤ D := by
  obtain ⟨p,hp,hd,_,he⟩ := h
  have hn := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).mpr hp
  have hr := (aeval_map_algebraMap ℚ x p).trans he
  have ha : IsAlgebraic ℚ x := ⟨_,hn,hr⟩
  rw [adjoin.finrank ha.isIntegral]
  exact ⟨ha.isIntegral,(natDegree_le_of_dvd (minpoly.dvd ℚ x hr) hn).trans
    (natDegree_map_le.trans hd)⟩

theorem pair (hx : RootBound D H x) (hy : RootBound D H y) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →ₐ[ℚ] ℝ) (u v : F) (m : ℤ),
      Module.finrank ℚ F ≤ D*D ∧ φ u = x ∧ φ v = y ∧
      m ≠ 0 ∧ |(m:ℝ)| ≤ H*H ∧ IsIntegral ℤ ((m:F)*u) ∧ IsIntegral ℤ ((m:F)*v) ∧
      house u ≤ H+1 ∧ house v ≤ H+1 := by
  let E := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let := adjoin.finiteDimensional hx.degree.1
  let := adjoin.finiteDimensional hy.degree.1
  let : FiniteDimensional ℚ E := finiteDimensional_sup _ _
  let : NumberField E := NumberField.mk
  let u : E := ⟨x,adjoin_simple_le_iff.mp le_sup_left⟩
  let v : E := ⟨y,adjoin_simple_le_iff.mp le_sup_right⟩
  obtain ⟨a,ha,h₁,hu,h₃⟩ := clear E.val (u := u) hx
  obtain ⟨b,hb,h₂,hv,h₄⟩ := clear E.val (u := v) hy
  refine ⟨E,_,_,E.val,u,v,a*b,(finrank_sup_le _ _).trans
    (Nat.mul_le_mul hx.degree.2 hy.degree.2),rfl,rfl,mul_ne_zero ha hb,?_,?_,?_,h₃,h₄⟩
  · rw [Int.cast_mul,abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Int.cast_mul,mul_comm (a:E),mul_assoc]
    exact (isIntegral_intCast b).mul hu
  rw [Int.cast_mul,mul_assoc]
  exact (isIntegral_intCast a).mul hv

end Erdos125.RootBound

namespace Erdos125.Elimination
open Finset Real

/-! ## Coefficients of products and sums of fixed-degree forms -/

section
open MvPolynomial
open scoped Classical

variable {r d e : ℕ} {A B n : ℝ} {P Q : Form r}

theorem Small.weaken (hp : Small d A P) (h : d ≤ e) (h' : A ≤ B) : Small e B P :=
  ⟨hp.1.trans h,fun a => (hp.2 a).trans h'⟩

theorem small_var (i : Fin r) (h : 1 ≤ A) : Small 1 A (X i) := by
  refine ⟨(totalDegree_X _).le,fun a => ?_⟩
  rw [coeff_X]
  split <;> simp [h,zero_le_one.trans h]

theorem small_const {z : ℤ} (h : |(z:ℝ)| ≤ A) : Small 0 A (C z : Form r) := by
  refine ⟨(totalDegree_C _).le,fun a => ?_⟩
  rw [coeff_C]
  split <;> simp [h,(abs_nonneg _).trans h]

theorem Small.plus (hp : Small d (exp (A*n)) P) (hq : Small e (exp (B*n)) Q)
    (hn : 1 ≤ n) : Small (max d e) (exp ((max A B+1)*n)) (P+Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),fun a => ?_⟩
  rw [AddMonoidAlgebra.coeff_add,add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add (hp.2 _) (hq.2 _)).trans (exp_plus hn))

theorem Small.minus (hp : Small d (exp (A*n)) P) (hq : Small e (exp (B*n)) Q)
    (hn : 1 ≤ n) : Small (max d e) (exp ((max A B+1)*n)) (P-Q) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le_max hp.1 hq.1),fun a => ?_⟩
  rw [AddMonoidAlgebra.coeff_sub,sub_apply,Int.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add (hp.2 _) (hq.2 _)).trans (exp_plus hn))

def overhead (r d : ℕ) : ℝ :=
  ↑((indices r d).sup (fun m => (antidiagonal m).card) : ℕ)

theorem Small.times (hp : Small d (exp (A*n)) P) (hq : Small e (exp (B*n)) Q)
    (hn : 1 ≤ n) : Small (d+e) (exp ((overhead r (d+e)+(A+B))*n)) (P*Q) := by
  have ht := (totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1)
  refine ⟨ht,fun a => ?_⟩
  by_cases ha : a ∈ (P*Q).support
  · have hm : ((antidiagonal a).card:ℝ) ≤ overhead r (d+e) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun m => (antidiagonal m).card)
        (in_indices.mpr ((le_totalDegree ha).trans ht)))
    have hk : ((antidiagonal a).card:ℝ) ≤ exp (overhead r (d+e)*n) := by
      have hh := (Nat.cast_nonneg _).trans hm
      linarith [le_mul_of_one_le_right hh hn,add_one_le_exp (overhead r (d+e)*n)]
    rw [coeff_mul,Int.cast_sum,add_mul,exp_add,add_mul,exp_add]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum (g := fun _ => exp (A*n) * exp (B*n)) ?_).trans ?_
    · intro p _
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) (exp_pos _).le
    rw [sum_const,nsmul_eq_mul]
    gcongr
  rw [MvPolynomial.notMem_support_iff.mp ha]
  simp [(exp_pos _).le]

theorem small_product (r d h : ℕ) (A : ℝ) :
    ∃ B : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ f : Fin h → Form r,
      (∀ i, Small d (exp (A*n)) (f i)) → Small (h*d) (exp (B*n)) (∏ i, f i) := by
  induction h with
  | zero =>
    refine ⟨0,fun n _ f _ => ?_⟩
    simpa using (small_const (r := r) (z := 1) (A := 1) (by norm_num))
  | succ h ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨overhead r (d+h*d)+(A+B),fun n hn f hf => ?_⟩
    rw [Fin.prod_univ_succ]
    simpa [Nat.succ_mul,add_comm (h*d) d] using
      (hf 0).times (hB n hn (fun i => f i.succ) (fun i => hf i.succ)) hn

theorem small_sum {ι : Type} {S : Finset ι} {f : ι → Form r}
    (hc : (S.card:ℝ) ≤ exp (A*n)) (hf : ∀ i ∈ S, Small d (exp (B*n)) (f i)) :
    Small d (exp ((A+B)*n)) (∑ i ∈ S, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1),fun a => ?_⟩
  rw [coeff_sum,Int.cast_sum,add_mul,exp_add]
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i hi => (hf i hi).2 a)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  gcongr

end

/-! ## Localizing an algebraic zero near two specified coordinates

Two circles restrict the first two coordinates to short intervals.
The integer coefficients of the circles depend only on the desired
localization accuracy, independently of the residual of the system.
-/
open MvPolynomial
open scoped Classical

private def circle (i j : Fin 4) (q m : ℤ) : Form 4 :=
  (C q * X i - C m)^2 + X j^2 - C 1

private theorem circle_value (i j : Fin 4) (q m : ℤ) (w : Fin 4 → ℝ) :
    value w (circle i j q m) = (q*w i - m)^2 + (w j)^2 - 1 := by
  have h (z : ℤ) : value w (C z) = z := eval₂Hom_C _ _ _
  rw [circle,map_sub,map_add,map_pow,map_pow,map_sub,map_mul,h,h,h,value_X,value_X,Int.cast_one]

private theorem circle_cost {L : ℝ} (hl : 0 < L) :
    ∃ A : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ (i j : Fin 4) (q m : ℤ),
      |(q:ℝ)| ≤ exp (L*n) → |(m:ℝ)| ≤ exp (L*n) →
      Small 4 (exp (A*n)) (circle i j q m ^ 2) := by
  refine ⟨?_,fun n hn i j q m hq hm => ?_⟩
  swap
  have he := one_le_exp (show 0 ≤ L*n from mul_nonneg hl.le (by linarith))
  have h₁ := ((small_const hq).times (small_var i he) hn).minus (small_const hm) hn
  have h₂ := small_var j he
  have h₃ := ((h₁.times h₁ hn).plus (h₂.times h₂ hn) hn).minus
    (small_const (z := 1) (by simpa using he : |((1:ℤ):ℝ)| ≤ exp (L*n))) hn
  simp only [circle,pow_two]
  exact h₃.times h₃ hn

private theorem circle_choice {n L x : ℝ} (hn : 1 ≤ n) (hL : 0 < L) (hx : |x| ≤ 1)
    (i j : Fin 4) :
    ∃ P : Form 4, ∃ y : ℝ, |y| ≤ 1 ∧
      (∃ q m : ℤ, |(q:ℝ)| ≤ exp ((L+3)*n) ∧ |(m:ℝ)| ≤ exp ((L+3)*n) ∧ P = circle i j q m) ∧
      (∀ w, w i = x → w j = y → value w P = 0) ∧
      (∀ w, value w P ^ 2 < 1 → |w i| < 4 ∧ |w j| < 4) ∧
      ∀ w, value w P = 0 → |w i - x| ≤ exp (-(L*n)) := by
  let q := ⌈exp ((L+1)*n)⌉
  let m := ⌊q*x⌋
  have hn' : 0 < n := by linarith
  have he : 2*exp (L*n) ≤ exp ((L+1)*n) := by
    rw [add_mul,one_mul,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp n]) (exp_pos _).le
  have hq := he.trans (Int.le_ceil _)
  have hp : 2 ≤ (q:ℝ) := by linarith [one_le_exp (show 0 ≤ L*n by positivity)]
  have hm : |q*x-m| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.floor_le (q*x)],by linarith [Int.lt_floor_add_one (q*x)]⟩
  let y := √(1-(q*x-m)^2)
  have hy : y^2 = 1-(q*x-m)^2 := sq_sqrt (by nlinarith only [hm,sq_abs (q*x-m),abs_nonneg (q*x-m)])
  refine ⟨circle i j q m,y,?_,⟨q,m,?_,?_,rfl⟩,?_,?_,?_⟩
  · rw [abs_le]; constructor <;> nlinarith only [hy,sq_nonneg (q*x-m)]
  · rw [abs_of_pos (by linarith : 0 < (q:ℝ)),show L+3 = (L+1)+2 by ring,add_mul,exp_add]
    have hu : (q:ℝ) < exp ((L+1)*n)+1 := Int.ceil_lt_add_one _
    nlinarith only [hn,hu,add_one_le_exp (2*n),one_le_exp (show 0 ≤ (L+1)*n by positivity)]
  · have hu : (q:ℝ) < exp ((L+1)*n)+1 := Int.ceil_lt_add_one _
    have ht : |q*x| ≤ q := by rw [abs_mul,abs_of_pos (by linarith : 0 < (q:ℝ))]; exact mul_le_of_le_one_right (by linarith) hx
    have hv : |(m:ℝ)| ≤ q+1 := by
      rw [show (m:ℝ) = q*x - (q*x-m) by ring]
      exact (abs_sub _ _).trans (add_le_add ht hm)
    rw [show L+3 = (L+1)+2 by ring,add_mul,exp_add]
    nlinarith only [hn,hu,hv,add_one_le_exp (2*n),one_le_exp (show 0 ≤ (L+1)*n by positivity)]
  · intro w hi hj
    rw [circle_value,hi,hj,hy]
    ring
  · intro w h
    rw [circle_value] at h
    have h₁ : |q*w i-m| < 2 := by
      have ht := sq_nonneg (w j)
      rw [abs_lt]; constructor <;> nlinarith only [h,ht,sq_nonneg ((q*w i-m)^2 + w j^2 - 2)]
    have h₂ : |w j| < 4 := by
      rw [abs_lt]; constructor <;>
        nlinarith only [h,sq_nonneg (q*w i-m),sq_nonneg ((q*w i-m)^2 + w j^2 - 2)]
    have h₃ : q*|w i-x| ≤ 3 := by
      rw [← abs_of_pos (by linarith : 0 < (q:ℝ)),← abs_mul,
        show (q:ℝ)*(w i-x) = (q*w i-m)-(q*x-m) by ring]
      exact (abs_sub _ _).trans (by linarith)
    refine ⟨?_,h₂⟩
    have ha := abs_add_le (w i-x) x
    rw [sub_add_cancel] at ha
    linarith only [ha,hx,h₃,mul_le_mul_of_nonneg_right hp (abs_nonneg (w i-x))]
  intro w h
  rw [circle_value] at h
  have hw : |q*w i-m| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [h,sq_nonneg (w j)]
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  have h₃ : q*|w i-x| ≤ 2 := by
    rw [← abs_of_pos (by linarith : 0 < (q:ℝ)),← abs_mul,
      show (q:ℝ)*(w i-x) = (q*w i-m)-(q*x-m) by ring]
    exact (abs_sub _ _).trans (by linarith)
  linarith only [h₃,mul_le_mul_of_nonneg_right hq (abs_nonneg (w i-x))]

/-- A small nonnegative residual depending only on coordinates 0 and 1
can be made zero at a nearby pair of algebraic numbers. -/
theorem nearby_zero (d : ℕ) (A : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ D : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → ∀ P : Form 4, Small d (exp (A*n)) P →
      (∀ w, 0 ≤ value w P) → ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      (∀ w, w 0 = x → w 1 = y → value w P ≤ exp (-((B+2)*n))) →
      ∃ w, value w P = 0 ∧ |w 0 - x| ≤ exp (-(L*n)) ∧ |w 1 - y| ≤ exp (-(L*n)) ∧
        RootBound D (exp (B*n)) (w 0) ∧ RootBound D (exp (B*n)) (w 1) := by
  obtain ⟨C,hC⟩ := circle_cost (show 0 < L+3 by positivity)
  let E := max A (max C C+1)+1
  obtain ⟨D,B,hB,h⟩ := minimum_bound 4 (max d 4) (max 0 E)
  refine ⟨D,B,hB,fun n hn P hp hP x y hx hy ht => ?_⟩
  have hn' : 0 < n := by linarith
  obtain ⟨F,u,hu,⟨q,m,hq,hm,rfl⟩,hf,hf',hf₀⟩ := circle_choice hn hL hx 0 2
  obtain ⟨G,v,hv,⟨s,l,hs,hl,rfl⟩,hg,hg',hg₀⟩ := circle_choice hn hL hy 1 3
  let f := circle 0 2 q m
  let g := circle 1 3 s l
  let Q := P + (f^2 + g^2)
  have hc : Small (max d 4) (exp (max 0 E*n)) Q := by
    apply (hp.plus ((hC n hn 0 2 q m hq hm).plus (hC n hn 1 3 s l hs hl) hn) hn).weaken
    · simp
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le)
  let a : Fin 4 → ℝ := ![x,y,u,v]
  have ha : ‖a‖ ≤ 4 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp [a] <;> linarith
  have ha' : value a Q ≤ exp (-((B+2)*n)) := by
    have h₁ : value a f = 0 := hf a rfl rfl
    have h₂ : value a g = 0 := hg a rfl rfl
    unfold Q
    rw [map_add,map_add,map_pow,map_pow,h₁,h₂]
    simpa using ht a rfl rfl
  have hv' : value a Q < 1 := ha'.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos (by positivity) hn')))
  have eq (w) : value w Q = value w P + (value w f ^ 2 + value w g ^ 2) := by
    simp only [Q,map_add,map_pow]
  have hout (w) (hw : 4 ≤ ‖w‖) : 1 ≤ value w Q := by
    by_contra! ht'
    rw [eq] at ht'
    have h₁ := hf' w (by change value w f ^ 2 < 1; linarith [hP w,sq_nonneg (value w g)])
    have h₂ := hg' w (by change value w g ^ 2 < 1; linarith [hP w,sq_nonneg (value w f)])
    apply hw.not_gt
    rw [pi_norm_lt_iff (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact h₁.1
    · exact h₂.1
    · exact h₁.2
    · exact h₂.2
  obtain ⟨w,hw,hr⟩ := h n hn Q hc a ha hv' hout
  have hz : value w Q ≤ 0 := by
    by_contra! hm'
    have hs' := (hr Q hc).gap hm'
    have hb := one_le_exp (show 0 ≤ B*n by positivity)
    have h₁ : exp (B*n)+1 ≤ exp ((B+2)*n) := by
      rw [add_mul,exp_add]
      nlinarith only [hn,hb,add_one_le_exp (2*n)]
    have h₂ := hw.trans ha'
    rw [exp_neg] at h₂
    exact hs'.not_ge ((mul_le_mul h₁ h₂ hm'.le (exp_pos _).le).trans_eq
      (mul_inv_cancel₀ (exp_pos _).ne'))
  rw [eq] at hz
  have hv₀ (i : Fin 4) := hr (X i) ((small_var i
    (one_le_exp (show 0 ≤ max 0 E*n from mul_nonneg (le_max_left _ _) hn'.le))).weaken
      (by omega) le_rfl)
  simp only [value_X] at hv₀
  have h₁ : value w f = 0 := by nlinarith only [hz,hP w,sq_nonneg (value w g)]
  have h₂ : value w g = 0 := by nlinarith only [hz,hP w,sq_nonneg (value w f)]
  rw [h₁,h₂] at hz
  exact ⟨w,le_antisymm (by linarith) (hP w),hf₀ w h₁,hg₀ w h₂,hv₀ _,hv₀ _⟩

end Erdos125.Elimination
