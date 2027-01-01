module

public import Solution.PolynomialBounds
public import Solution.Shifts

/-! # Counting starts in short intervals -/

@[expose] public section
noncomputable section
namespace Erdos125.Elimination

/-! ## Polynomial equations for approximate product relations -/
open MvPolynomial Real Finset
open scoped Classical

variable {h n : ℕ} {a b : ℕ → ℤ} {S : Finset ℕ} {x y : ℝ}

def crossForm (a b : ℕ → ℤ) (f g : Fin h → ℕ) : Form 4 :=
  ∏ j, (C (b (f j))+X 1) * (C (a (g j))+X 0)

def cross (a b : ℕ → ℤ) (x y : ℝ) (f g : Fin h → ℕ) :=
  ∏ j, (b (f j)+y)*(a (g j)+x)

def mismatch (a b : ℕ → ℤ) (p : (Fin h → ℕ) × (Fin h → ℕ)) :=
  (crossForm a b p.1 p.2 - crossForm a b p.2 p.1)^2

theorem mismatch_value (f g : Fin h → ℕ) (w : Fin 4 → ℝ) :
    value w (mismatch a b (f,g)) =
      (cross a b (w 0) (w 1) f g - cross a b (w 0) (w 1) g f)^2 := by
  have hc (z : ℤ) : value w (C z) = z := eval₂Hom_C _ _ _
  simp only [mismatch,crossForm,map_pow,map_sub,map_prod,map_mul,map_add,hc,value_X,cross]

theorem mismatch_bound (h : ℕ) :
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ (S : Finset ℕ) (a b : ℕ → ℤ) (x y : ℝ),
      ShiftData S n a b x y → ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
      Small (h*2+h*2) (exp (A*n)) (mismatch a b (f,g)) := by
  obtain ⟨C₀,hc⟩ := small_product 4 2 h (overhead 4 2 + (5+5))
  refine ⟨?_,fun n hn S a b x y hd f g hf hg => ?_⟩
  swap
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlin (z : ℤ) (hz : |(z:ℝ)| ≤ exp (4*n)) (i : Fin 4) :
      Small 1 (exp (5*n)) (C z + X i) := by
    have hl := (small_const hz).plus (small_var i (one_le_exp (show 0 ≤ (4:ℝ)*n by positivity))) hn'
    norm_num at hl
    exact hl
  have step (u v : Fin h → ℕ) (hu : ∀ j, u j ∈ S) (hv : ∀ j, v j ∈ S) :
      Small (h*2) (exp (C₀*n)) (crossForm a b u v) :=
    hc n hn' _ fun j => (hlin _ (hd.bounds _ (hu j)).2.1 1).times
      (hlin _ (hd.bounds _ (hv j)).1 0) hn'
  have H := (step f g hf hg).minus (step g f hg hf) hn'
  rw [max_self] at H
  simpa only [mismatch,pow_two] using H.times H hn'

private theorem cross_info (hn : 1 ≤ n) (hd : ShiftData S n a b x y)
    {f g : Fin h → ℕ} (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S) :
    0 < cross a b x y f g ∧ cross a b x y f g ≤ exp (10*h*n) ∧
    log (cross a b x y f g) = (∑ j, log (b (f j)+y)) + ∑ j, log (a (g j)+x) := by
  have hb (j) := hd.bounds _ (hf j)
  have ha (j) := hd.bounds _ (hg j)
  have h₁ (j) : 0 < b (f j)+y := zero_lt_one.trans_le (hb j).2.2.2
  have h₂ (j) : 0 < a (g j)+x := zero_lt_one.trans_le (ha j).2.2.1
  unfold cross
  refine ⟨prod_pos (fun j _ => mul_pos (h₁ j) (h₂ j)),?_,?_⟩
  · have step (z t : ℝ) (hz : |z| ≤ exp (4*n)) (ht : |t| ≤ 1) : z+t ≤ exp (5*n) := by
      have he : exp (4*n) + exp (4*n) ≤ exp (5*n) := by
        simpa [show (4:ℝ)+1=5 by norm_num] using (exp_plus (x := 4) (y := 4) (by exact_mod_cast hn : (1:ℝ) ≤ n))
      linarith [one_le_exp (show 0 ≤ (4:ℝ)*n by positivity),le_abs_self z,le_abs_self t]
    rw [show (10:ℝ)*h*n = h*(5*n+5*n) by ring,exp_natCast_mul,exp_add]
    conv_rhs => rw [← Fintype.card_fin h,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun j _ => (mul_pos (h₁ j) (h₂ j)).le) (fun j _ => mul_le_mul (step _ _ (hb j).2.1 hd.small.2)
      (step _ _ (ha j).1 hd.small.1) (h₂ j).le (exp_pos _).le)
  rw [log_prod (fun i _ => (mul_pos (h₁ i) (h₂ i)).ne'),← sum_add_distrib]
  exact sum_congr rfl fun i _ => log_mul (h₁ i).ne' (h₂ i).ne'

def almost (J : ℝ) (n : ℕ) (a b : ℕ → ℤ) (x y : ℝ) (f g : Fin h → ℕ) :=
  |(∑ j, shiftLog a b x y (f j)) - ∑ j, shiftLog a b x y (g j)| ≤ exp (-(J*n))

theorem mismatch_small (hn : 1 ≤ n) (hd : ShiftData S n a b x y)
    {f g : Fin h → ℕ} (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S)
    {B : ℝ} (hB : 0 < B) (he : almost (B+14*h+4) n a b x y f g)
    {w : Fin 4 → ℝ} (hw : w 0 = x) (hw' : w 1 = y) :
    value w (mismatch a b (f,g)) ≤ exp (-((B+4*h+2)*n)) := by
  obtain ⟨hu,_,hu'⟩ := cross_info hn hd hf hg
  obtain ⟨hv,hv₀,hv'⟩ := cross_info hn hd hg hf
  let u := cross a b x y f g
  let v := cross a b x y g f
  let J := B+14*h+4
  have hl : |log (u/v)| ≤ exp (-(J*n)) := by
    rw [log_div hu.ne' hv.ne',hu',hv']
    simp only [almost,shiftLog,sum_sub_distrib] at he
    convert he using 2
    ring
  have ht := (abs_exp_sub_one_le
    (hl.trans (exp_le_one_iff.mpr (by unfold J; simp; positivity)))).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  rw [exp_log (div_pos hu hv),div_sub_one hv.ne',abs_div,abs_of_pos hv,div_le_iff₀ hv] at ht
  have hk : |u-v| ≤ exp ((1-J+10*h)*n) := by
    refine ht.trans ?_
    conv_rhs => rw [add_mul,sub_mul,one_mul,exp_add,exp_sub,div_eq_mul_inv,← exp_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn,add_one_le_exp n]) (by positivity))
        hv₀ hv.le (by positivity)
  rw [mismatch_value,hw,hw']
  refine (sq_le_sq.mpr (hk.trans (le_abs_self _))).trans ?_
  rw [← exp_natCast_mul,exp_le_exp]
  unfold J
  push_cast
  nlinarith [mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) n)]

theorem shift_roots (h : ℕ) {L : ℝ} (hl : 0 < L) :
    ∃ (D : ℕ) (B J : ℝ), 0 < B ∧ 0 < J ∧
    ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, (S.card:ℝ) ≤ 2*exp n →
    ∀ (a b : ℕ → ℤ) (x y : ℝ), ShiftData S n a b x y →
    ∃ u v, RootBound D (exp (B*n)) u ∧ RootBound D (exp (B*n)) v ∧
      |u-x| ≤ exp (-(L*n)) ∧ |v-y| ≤ exp (-(L*n)) ∧
      ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) → almost J n a b x y f g →
        cross a b u v f g = cross a b u v g f := by
  obtain ⟨A,ha⟩ := mismatch_bound h
  obtain ⟨D,B,hB,hz⟩ := nearby_zero (h*2+h*2) (4*h+A) hl
  let J := B+14*h+4
  refine ⟨D,B,J,hB,by unfold J; positivity,fun n hn S hs a b x y hd => ?_⟩
  let T := Fintype.piFinset fun _ : Fin h => S
  let U := (T ×ˢ T).filter fun p => almost J n a b x y p.1 p.2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : (U.card:ℝ) ≤ exp (4*h*n) := by
    have ht : (T.card:ℝ) ≤ exp (2*h*n) := by
      simp only [T,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
      rw [show (2:ℝ)*h*n = h*(n+n:ℝ) by ring,exp_natCast_mul,exp_add]
      exact pow_le_pow_left₀ (by positivity) (hs.trans (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp n]) (by positivity))) _
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [card_product,Nat.cast_mul,show (4:ℝ)*h*n = 2*h*n + 2*h*n by ring,exp_add]
    exact mul_self_le_mul_self (by positivity) ht
  have mem {p} (hp : p ∈ U) :
      (∀ j, p.1 j ∈ S) ∧ (∀ j, p.2 j ∈ S) ∧ almost J n a b x y p.1 p.2 := by
    simpa only [U,T,mem_filter,mem_product,Fintype.mem_piFinset,and_assoc] using hp
  let P := ∑ p ∈ U, mismatch a b p
  have pos (w : Fin 4 → ℝ) (p : (Fin h → ℕ) × (Fin h → ℕ)) :
      0 ≤ value w (mismatch a b p) := by rw [mismatch_value]; exact sq_nonneg _
  have hp : Small (h*2+h*2) (exp ((4*h+A)*n)) P :=
    small_sum hc fun _ hu => ha n hn S a b x y hd _ _ (mem hu).1 (mem hu).2.1
  have hp' (w) : 0 ≤ value w P := by
    unfold P
    rw [map_sum]
    exact sum_nonneg fun p _ => pos w p
  have test (w : Fin 4 → ℝ) (hx : w 0 = x) (hy : w 1 = y) :
      value w P ≤ exp (-((B+2)*n)) := by
    unfold P
    rw [map_sum]
    refine (Finset.sum_le_sum (s := U) (fun p hu =>
      mismatch_small hn hd (mem hu).1 (mem hu).2.1 hB (mem hu).2.2 hx hy)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  obtain ⟨w,hw,h₁,h₂,h₃,h₄⟩ := hz n hn' P hp hp' x y hd.small.1 hd.small.2 test
  refine ⟨_,_,h₃,h₄,h₁,h₂,fun f g hf hg he => ?_⟩
  have hu : (f,g) ∈ U := mem_filter.mpr ⟨mem_product.mpr
    ⟨Fintype.mem_piFinset.mpr hf,Fintype.mem_piFinset.mpr hg⟩,he⟩
  unfold P at hw
  rw [map_sum] at hw
  have hv := (sum_eq_zero_iff_of_nonneg (fun p _ => pos w p)).mp hw (f,g) hu
  rw [mismatch_value] at hv
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

end Erdos125.Elimination

namespace Erdos125

/-! ## The short-window estimate

A single signed denominator clears both shifts. The estimates below
use the available separation before dropping any members of the fiber.
-/
open Elimination NumberField Real Finset Filter
open scoped Classical

variable {n : ℕ} {S : Finset ℕ} {a b : ℕ → ℤ} {x y u v : ℝ}

private def accuracy := 4 + 2*logFactor + 20

private theorem stable (hn : 1 ≤ n) (hd : ShiftData S n a b x y)
    (hu : |u-x| ≤ exp (-(accuracy*n))) (hv : |v-y| ≤ exp (-(accuracy*n))) :
    (∀ i ∈ S, 0 < a i+u ∧ 0 < b i+v) ∧
      Set.InjOn (fun i => (b i+v)/(a i+u)) S := by
  let e := exp (-(accuracy*n))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hf := logFactor_pos
  have he : 16*e < exp (-((4+2*logFactor)*n)) := by
    have ht : 16 < exp (20*n) := by linarith [add_one_le_exp (20*n)]
    refine (mul_lt_mul_of_pos_right ht (exp_pos _)).trans_eq ?_
    unfold accuracy
    rw [← exp_add]
    congr 1
    ring
  have he' : e ≤ 1/4 := by
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr
      (show 0 ≤ (4+2*logFactor)*n by positivity))]
  have h₁ (i) (hi : i ∈ S) : 1/4 < a i+u ∧ 1/4 < b i+v := by
    obtain ⟨_,_,ha,hb⟩ := hd.bounds i hi
    have hu' : -e ≤ u-x := (abs_le.mp hu).1
    have hv' : -e ≤ v-y := (abs_le.mp hv).1
    constructor <;> linarith
  have h₂ (i) (hi : i ∈ S) :
      |log ((b i+v)/(a i+u)) - shiftLog a b x y i| ≤ 8*e := by
    obtain ⟨_,_,ha,hb⟩ := hd.bounds i hi
    obtain ⟨h₃,h₄⟩ := h₁ i hi
    have ha' := log_diff h₃ (by linarith : 1/4 < a i+x)
    have hb' := log_diff h₄ (by linarith : 1/4 < b i+y)
    rw [add_sub_add_left_eq_sub] at ha' hb'
    rw [log_div (by linarith) (by linarith),shiftLog,abs_le]
    change |u-x| ≤ e at hu
    change |v-y| ≤ e at hv
    constructor <;> linarith [(abs_le.mp ha').1,(abs_le.mp ha').2,
      (abs_le.mp hb').1,(abs_le.mp hb').2]
  refine ⟨fun i hi => ⟨lt_trans (by norm_num) (h₁ i hi).1,
    lt_trans (by norm_num) (h₁ i hi).2⟩,?_⟩
  intro i hi j hj heq
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi heq.symm (by omega)).symm
  rcases h.eq_or_lt with h|h
  · exact h
  apply False.elim
  have hgap := he.trans_le (hd.gap i hi j hj h)
  have h₃ := abs_le.mp (h₂ i hi)
  have h₄ := abs_le.mp (h₂ j hj)
  dsimp at heq
  rw [heq] at h₃
  exact hgap.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

variable {K : Type} [Field K] [NumberField K] {m : ℤ} {B : ℝ}

private def liftShift (m : ℤ) (w : K) (hw : IsIntegral ℤ ((m:K)*w)) (z : ℤ) : 𝓞 K :=
  ⟨(m:K)*(z+w),by
    rw [mul_add]
    exact ((isIntegral_intCast m).mul (isIntegral_intCast z)).add hw⟩

private theorem lift_size {w : K} {hw : IsIntegral ℤ ((m:K)*w)} (hn : 1 ≤ n) (hB : 0 < B)
    (hm : |(m:ℝ)| ≤ exp (B*n)*exp (B*n)) (hc : house w ≤ exp (B*n)+1)
    {z : ℤ} (hz : |(z:ℝ)| ≤ exp (4*n)) :
    house (liftShift m w hw z:K) ≤ exp ((2*B+max 4 (B+1)+1)*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : house ((z:K)+w) ≤ exp ((max 4 (B+1)+1)*n) := by
    refine (house_add_le _ _).trans ?_
    rw [house_intCast,Int.cast_abs]
    have he : exp (B*n)+1 ≤ exp ((B+1)*n) := by
      rw [add_mul,one_mul,exp_add]
      nlinarith [one_le_exp (show 0 ≤ B*n by positivity),add_one_le_exp n]
    exact (add_le_add hz (hc.trans he)).trans (exp_plus hn')
  apply (house_mul_le (m:K) ((z:K)+w)).trans
  rw [house_intCast,Int.cast_abs,add_assoc (2*B),add_mul,exp_add,
    show 2*B*(n:ℝ) = B*n+B*n by ring,exp_add]
  exact mul_le_mul hm h₁ (house_nonneg _) (by positivity)

private theorem lift_eval (φ : K →ₐ[ℚ] ℝ) {w : K}
    (hw : IsIntegral ℤ ((m:K)*w)) (z : ℤ) :
    φ (liftShift m w hw z:K) = m*((z:ℝ)+φ w) := by
  change φ ((m:K)*(z+w)) = _
  rw [map_mul,map_intCast,map_add,map_intCast]

theorem shift_encoding : ShiftEncoding := by
  intro h _
  have hl : 0 < accuracy := by unfold accuracy; have := logFactor_pos; positivity
  obtain ⟨D,B,J,hB,hJ,hr⟩ := shift_roots h hl
  refine ⟨J,hJ,fun ε hε => ?_⟩
  let A := 2*B+max 4 (B+1)+1
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop 1,field_code (D*D) hA hε] with n hn hcode
  intro S hs a b x y hd
  obtain ⟨u,v,hu,hv,h₁,h₂,he⟩ := hr n hn S hs a b x y hd
  obtain ⟨hpos,hi⟩ := stable hn hd h₁ h₂
  obtain ⟨F,_,_,φ,U,V,m,hD,hu',hv',hm,hm',hU,hV,hu₀,hv₀⟩ := hu.pair hv
  let c := fun i => liftShift m V hV (b i)
  let d := fun i => liftShift m U hU (a i)
  have hm₀ : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hx (i) : φ (c i:F) = m*(b i+v) := (lift_eval φ hV _).trans (by rw [hv'])
  have hy (i) : φ (d i:F) = m*(a i+u) := (lift_eval φ hU _).trans (by rw [hu'])
  have eq (i) : φ ((c i:F)/(d i:F)) = (b i+v)/(a i+u) := by
    rw [map_div₀,hx,hy,mul_div_mul_left _ _ hm₀]
  have model : Model S (A*n) c d := by
    constructor
    · intro i hi'
      constructor
      · intro hz
        have hh := hx i
        rw [hz,RingOfIntegers.coe_eq_algebraMap,map_zero,map_zero] at hh
        exact mul_ne_zero hm₀ (hpos i hi').2.ne' hh.symm
      intro hz
      have hh := hy i
      rw [hz,RingOfIntegers.coe_eq_algebraMap,map_zero,map_zero] at hh
      exact mul_ne_zero hm₀ (hpos i hi').1.ne' hh.symm
    · exact fun i hi' => ⟨lift_size hn hB hm' hv₀ (hd.bounds i hi').2.1,
        lift_size hn hB hm' hu₀ (hd.bounds i hi').1⟩
    intro i hi' j hj hij
    exact hi hi' hj ((eq i).symm.trans ((congrArg φ hij).trans (eq j)))
  obtain ⟨T,hT,hsize,k,z,hz,hw,hp⟩ := hcode F hD S c d model
  refine ⟨T,hT,hsize,k,z,hz,hw,fun f g hf hg hfg => hp h f g hf hg ?_⟩
  apply φ.injective
  rw [map_prod,map_prod]
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,eq,prod_div_distrib]
  have hnz {p : Fin h → ℕ} (h : ∀ j, p j ∈ T) : (∏ j, (a (p j)+u)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => (hpos _ (hT (h j))).1.ne'
  rw [div_eq_div_iff (hnz hf) (hnz hg)]
  simpa only [cross,prod_mul_distrib] using
    he f g (fun j => hT (hf j)) (fun j => hT (hg j)) hfg

theorem short_count : ShortCount := shift_encoding.fibers.short

end Erdos125
