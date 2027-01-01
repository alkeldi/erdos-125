module

public import Solution.Products
import Mathlib.Analysis.PSeries

/-! # Shared blocks and simultaneous shifts -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Shared blocks of signed digits

If every fiber is small, the mean number of changes in each block
is large. The length of block j grows geometrically. Weighting a change
by exp(-A(j+1)) gives a harmonic lower bound on the mean, which eventually
exceeds the total budget.
-/

def blockCode (n m i : ℕ) (x : ℝ) :=
  (code 3 m (x*3^n), code 4 m (ratio i*x*4^n))

def pairedChanges (i n : ℕ) (x : ℝ) :=
  changes 3 n x + changes 4 n (ratio i*x)

/-- Bound a set on which the transitions coincide in both bases from
position n up to Tn. The starting integer parts may differ. -/
def FiberCount : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T : ℕ, 1 ≤ T ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ d : ℕ in atTop, ∀ s n : ℕ, log d ≤ n → (n:ℝ) ≤ C*log d →
    ∀ S ⊆ Icc s (s+d), ∀ x : ℕ → ℝ, (∀ i ∈ S, x i ∈ Set.Icc (1/3:ℝ) 1) →
    (∀ i ∈ S, ∀ j ∈ S, blockCode n (T*n-n) i (x i) = blockCode n (T*n-n) j (x j)) →
    (S.card:ℝ) ≤ exp (η*log d)

private theorem changes_add (b n m : ℕ) (x : ℝ) :
    changes b (n+m) x = changes b n x + changes b m (x*b^n) := by
  simp [changes,sum_range_add,pow_add,mul_assoc]

private theorem block_mass (n m i : ℕ) (x : ℝ) (a : ℝ) :
    let p := blockCode n m i x
    codeMass (exp (-a)) p.1 * codeMass (exp (-a)) p.2 =
      exp (-a * ((pairedChanges i (n+m) x:ℝ) - pairedChanges i n x)) := by
  simp only [blockCode,code_value,← exp_natCast_mul,← exp_add,pairedChanges,changes_add,
    Nat.cast_add,Nat.cast_ofNat]
  congr 1
  ring

private theorem fiber_mass (S : Finset ℕ) (x : ℕ → ℝ) (n m : ℕ) (a E : ℝ)
    (h : ∀ U ⊆ S,
      (∀ i ∈ U, ∀ j ∈ U, blockCode n m i (x i) = blockCode n m j (x j)) →
      (U.card:ℝ) ≤ exp E) :
    ∑ i ∈ S, exp (-a * ((pairedChanges i (n+m) (x i):ℝ) - pairedChanges i n (x i))) ≤
      exp (E + 8*m*exp (-a)) := by
  let f (i) := blockCode n m i (x i)
  let z := exp (-a)
  let A := alphabet m ×ˢ alphabet m
  let w (p : (Fin m → ℤ) × (Fin m → ℤ)) := codeMass z p.1 * codeMass z p.2
  have hf (i) (_ : i ∈ S) : f i ∈ A :=
    mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun _ => correction_mem (by decide : 3 ≤ 4) _,
      Fintype.mem_piFinset.mpr fun _ => correction_mem le_rfl _⟩
  have hm : ∑ p ∈ A, w p ≤ exp (8*m*z) := by
    simp only [A,w,sum_product,← mul_sum,codeMass_sum,← sum_mul,← pow_add]
    have hz : 1+4*z ≤ exp (4*z) := by linarith [add_one_le_exp (4*z)]
    refine (pow_le_pow_left₀ (by unfold z; positivity) hz _).trans_eq ?_
    rw [← exp_natCast_mul, Nat.cast_add]; congr 1; ring
  rw [← sum_fiberwise_of_maps_to hf,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  let U := S.filter fun i => f i = p
  have hu : (U.card:ℝ) ≤ exp E :=
    h U (filter_subset _ _) fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hw : 0 ≤ w p :=
    mul_nonneg (codeMass_nonneg (exp_pos _).le _) (codeMass_nonneg (exp_pos _).le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hw)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← block_mass, ← (mem_filter.mp hi).2]

private theorem mean_lower {S : Finset ℕ} {f : ℕ → ℝ} {a F E : ℝ}
    (hS : exp (E+F) ≤ S.card) (h : ∑ i ∈ S, exp (-a*f i) ≤ exp E) :
    S.card * F ≤ a * ∑ i ∈ S, f i := by
  have ht : ∑ i ∈ S, (F - a*f i + 1) ≤ (S.card:ℝ) := by
    rw [exp_add,mul_comm] at hS
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans hS)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← exp_add,neg_mul,← sub_eq_add_neg]
    exact add_one_le_exp _
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  linarith

private theorem depth_cost {A ε z : ℝ} {T m j : ℕ} (hA : (T:ℝ) ≤ exp A)
    (ha : 64*T ≤ ε*exp A) (hz : 0 ≤ z) (hm : (m:ℝ) ≤ (T:ℝ)^(j+1)*(2*z)) :
    8*m*exp (-(A*(j+1))) ≤ ε/4*z := by
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    mul_comm A, add_mul,one_mul,exp_add,exp_natCast_mul]
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ha (pow_nonneg (exp_pos A).le j))) hz
  rw [pow_succ] at hm
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA j)
    (show 0 ≤ (T:ℝ)*z by positivity)]

private theorem block_limit {T J : ℕ} (hT : 1 ≤ T) {A ε M z : ℝ} (hA : 0 < A)
    (hz : 0 < z) (he : 0 < ε)
    (hJ : 4*A*M/ε < ∑ j ∈ range J, 1/((j:ℝ)+1))
    (S : Finset ℕ) (x : ℕ → ℝ) (n : ℕ → ℕ) (hn : ∀ j, n (j+1) = T*n j)
    (hc : ∀ i ∈ S, (pairedChanges i (n J) (x i):ℝ) ≤ M*z)
    (h : ∀ j ∈ range J, let m := T*n j - n j
      8*m*exp (-(A*(j+1))) ≤ ε/4*z ∧
      ∀ U ⊆ S, (∀ i ∈ U, ∀ k ∈ U, blockCode (n j) m i (x i) = blockCode (n j) m k (x k)) →
        (U.card:ℝ) ≤ exp (ε/2*z)) :
    (S.card:ℝ) ≤ exp (ε*z) := by
  by_contra! hs
  have hpos := (exp_pos _).trans hs
  let P j := ∑ i ∈ S, (pairedChanges i (n j) (x i):ℝ)
  have hstep (j) (hj : j ∈ range J) :
      S.card * (ε/4*z) * (1/((j:ℝ)+1)) ≤ A * (P (j+1) - P j) := by
    obtain ⟨hd,hf⟩ := h j hj
    have ht := fiber_mass S x (n j) _ (A*(j+1)) (ε/2*z) hf
    have hh := mean_lower (F := ε/4*z) ((exp_le_exp.mpr
      (by linarith : ε/2*z + 8*((T*n j-n j:ℕ):ℝ)*exp (-(A*(j+1))) + ε/4*z ≤ ε*z)).trans hs.le) ht
    have hn' := Nat.le_mul_of_pos_left (n j) hT
    rw [Nat.add_sub_of_le hn', ← hn j, sum_sub_distrib] at hh
    unfold P
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hsum := sum_le_sum hstep
  rw [← mul_sum,← mul_sum,sum_range_sub] at hsum
  have hmax : P J ≤ S.card*(M*z) := by
    simpa using (sum_le_sum (s := S) (fun i hi => hc i hi))
  have hmin : 0 ≤ P 0 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ht := mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hJ)
    (show 0 < S.card*z by positivity)
  linarith [mul_le_mul_of_nonneg_left hmax hA.le, mul_nonneg hA.le hmin]

theorem FiberCount.short (h : FiberCount) : ShortCount := by
  intro M ε _ he
  obtain ⟨T,hT,h⟩ := h (ε/2) (by positivity)
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  let A := (T:ℝ) + 64*T/ε
  have ha : 0 < A := by unfold A; positivity
  have ha₁ : (T:ℝ) ≤ exp A := by
    refine le_trans ?_ (add_one_le_exp A)
    unfold A
    linarith [show 0 ≤ 64*(T:ℝ)/ε by positivity]
  have ha₂ : 64*T ≤ ε*exp A := by
    rw [mul_comm ε,← div_le_iff₀ he]
    exact le_trans (by unfold A; linarith) (add_one_le_exp A)
  obtain ⟨J,hJ⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (4*A*M/ε))).exists
  let C := 2*(T:ℝ)^J
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  have ht' := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h C hC,ht'.eventually_ge_atTop 1] with d hbound hz
  intro s
  change 1 ≤ log d at hz
  let N := ⌈2*C*log d⌉₊
  let n (j : ℕ) := T^j*⌈log d⌉₊
  have hn (j) : n (j+1) = T*n j := by simp [n,pow_succ',mul_assoc]
  have hlow (j) : log d ≤ (n j:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (pow_pos hT j)))
  have hu (j) : (n j:ℝ) ≤ (T:ℝ)^j*(2*log d) := by
    unfold n
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one (log_natCast_nonneg d)])
      (by positivity)
  have htop : 2*n J ≤ N := by
    have h₂ : (2:ℝ)*n J ≤ 2*C*log d := by unfold C; linarith [hu J]
    exact_mod_cast h₂.trans (Nat.le_ceil _)
  let S := (Icc s (s+d)).filter fun i => (defect i N:ℝ) ≤ M*log d
  choose x hx hxe using fun i => realizes i N
  refine block_limit hT ha (by linarith : 0 < log d) he hJ S x n hn ?_ ?_
  · intro i hi
    have hw : n J ≤ width N := by
      apply Nat.le_log_of_pow_le (by decide)
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 3) htop)
      rw [pow_mul 3 2]
      exact Nat.pow_le_pow_left (by decide : 4 ≤ 3^2) (n J)
    refine le_trans ?_ (mem_filter.mp hi).2
    rw [← hxe]
    exact Nat.cast_le.mpr (Nat.add_le_add (changes_mono _ _ (by omega))
      (changes_mono _ _ (hw.trans (span_ge ..))))
  intro j hj
  constructor
  · refine depth_cost ha₁ ha₂ (by linarith) ?_
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ((congrArg Nat.cast (hn j).symm).le.trans
      (hu (j+1)))
  · intro U hU hsame
    have hpow : (T:ℝ)^j ≤ (T:ℝ)^J := pow_le_pow_right₀ (by exact_mod_cast hT) (mem_range.mp hj).le
    have hmax : (n j:ℝ) ≤ C*log d := by
      unfold C
      linarith [hu j,mul_le_mul_of_nonneg_right hpow (log_natCast_nonneg d)]
    exact hbound s (n j) (hlow j) hmax U (hU.trans (filter_subset _ _)) x (fun i _ => hx i) hsame

/-! ## Separation from fractions and stability of product identities -/

theorem ratio_log_gap {i j d a b : ℕ} (hij : i < j) (hd : j-i ≤ d)
    (ha : 0 < a) (hb : 0 < b) (hs : a < 3^(j-i))
    {H : ℝ} (hh : 1 ≤ H) (hua : log a ≤ H) (hub : log b ≤ H) :
    exp (-(logFactor * (1+log d) * H)) <
      2 * |(log (ratio j) - log (ratio i)) + (log a - log b)| := by
  have hq := Nat.sub_pos_of_lt hij
  have hn := power_ratio_ne (p := width j - width i) ha hb hs
  have hl := log_separation ha hb hh hua hub (width_sub hij.le) hq hn
  rw [ratio_quotient hij] at hl hn
  have ht := exp_lt_exp.mpr hl
  rw [exp_log (abs_pos.mpr (sub_ne_zero.mpr hn))] at ht
  have hi : 0 < ratio i := by linarith [(ratio_bounds i).1]
  have hj : 0 < ratio j := by linarith [(ratio_bounds j).1]
  let X := ratio j / ratio i * (a/(b:ℝ))
  have hx : 0 < X := by unfold X; positivity
  have he : log X = (log (ratio j) - log (ratio i)) + (log a - log b) := by
    unfold X
    rw [log_mul (by positivity) (by positivity), log_div hj.ne' hi.ne',
      log_div (by positivity) (by positivity)]
  rw [← he]
  have hp : 0 < H := by linarith
  have hF := logFactor_pos
  rcases le_total |log X| 1 with h|h
  · have hu := abs_exp_sub_one_le h
    rw [exp_log hx] at hu
    refine lt_of_le_of_lt (exp_le_exp.mpr ?_) (ht.trans_le hu)
    exact neg_le_neg (by gcongr)
  · have h₁ : 0 ≤ log d := log_natCast_nonneg _
    have hz : exp (-(logFactor * (1+log d) * H)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith

/-- Approximate a logarithmic slope by a common shift plus an individual value. -/
def Tracks (S : Finset ℕ) (p : ℕ → ℝ) (c e : ℝ) :=
  ∀ i ∈ S, |p i - (log (ratio i) + c)| ≤ e

theorem Tracks.sum {S : Finset ℕ} {p : ℕ → ℝ} {c e : ℝ} (h : Tracks S p c e)
    {k : ℕ} (f g : Fin k → ℕ) (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S)
    (he : (∏ j, ratio (f j)) = ∏ j, ratio (g j)) :
    |(∑ j, p (f j)) - ∑ j, p (g j)| ≤ 2*k*e := by
  have hp (j : ℕ) : ratio j ≠ 0 := by linarith [(ratio_bounds j).1]
  have hh := congrArg log he
  rw [log_prod (fun i _ => hp _),log_prod (fun i _ => hp _)] at hh
  have hu (q : Fin k → ℕ) (hq : ∀ j, q j ∈ S) :
      |(∑ j, p (q j)) - ((∑ j, log (ratio (q j))) + k*c)| ≤ k*e := by
    simpa [sum_sub_distrib,sum_add_distrib] using
      (abs_sum_le_sum_abs (fun j => p (q j) - (log (ratio (q j)) + c)) univ).trans
        (sum_le_sum (fun j _ => h _ (hq j)))
  have ht := hu f hf
  rw [hh] at ht
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
    (abs_le.mp (hu g hg)).1,(abs_le.mp (hu g hg)).2])

/-! ## From shared digits to two shifted integer families

Within one fiber, the errors in rounding at position n agree up to
the resolution of the common block. Choose one reference point for both
shifts. The logarithms of the resulting ratios track the orbit up to
a common additive constant, which drops out of product identities.
-/

def shiftLog (a b : ℕ → ℤ) (X Y : ℝ) (i : ℕ) :=
  log (b i + Y) - log (a i + X)

structure ShiftData (S : Finset ℕ) (n : ℕ) (a b : ℕ → ℤ) (X Y : ℝ) : Prop where
  small : |X| ≤ 1 ∧ |Y| ≤ 1
  bounds : ∀ i ∈ S, |(a i:ℝ)| ≤ exp (4*n) ∧ |(b i:ℝ)| ≤ exp (4*n) ∧
    1 ≤ a i + X ∧ 1 ≤ b i + Y
  gap : ∀ i ∈ S, ∀ j ∈ S, i < j →
    exp (-((4 + 2*logFactor)*n)) ≤ |shiftLog a b X Y j - shiftLog a b X Y i|

private theorem coordinate {b n m : ℕ} (hb : 3 ≤ b) (hb' : b ≤ 4) (hn : 3 ≤ n)
    {x y : ℝ} (hx : x ∈ Set.Icc (1/12:ℝ) 1)
    (hc : code b m (x*b^n) = code b m (y*b^n)) :
    let a := round (x*b^n)
    let U := y*b^n - round (y*b^n)
    |(a:ℝ)| ≤ exp (4*n) ∧ 1 ≤ a + U ∧
      |log (a + U) - (log x + n*log b)| ≤ 4 * exp (-(m:ℝ)/2) := by
  intro a U
  have hb₁ : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hb₂ : (b:ℝ) ≤ 4 := by exact_mod_cast hb'
  have hb₀ : 0 < (b:ℝ) := by linarith
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 27 ≤ (b:ℝ)^n := calc
    _ = (3:ℝ)^3 := by norm_num
    _ ≤ _ := (pow_le_pow_left₀ (by norm_num) hb₁ _).trans (pow_le_pow_right₀ (by linarith) hn)
  have hz := mul_le_mul_of_nonneg_right hx.1 (by positivity : 0 ≤ (b:ℝ)^n)
  have ha := abs_le.mp (abs_sub_round (x*b^n))
  have hU : |U| ≤ 1/2 := abs_sub_round _
  have hlo : 1 ≤ a + U := by unfold a; linarith [ha.2,(abs_le.mp hU).1]
  refine ⟨?_,hlo,?_⟩
  · have he : 2*(b:ℝ)^n ≤ exp (4*n) := by
      rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
      nlinarith [log_le_sub_one_of_pos hb₀,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans _ he
    unfold a
    exact abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,
      mul_le_of_le_one_left (by positivity : 0 ≤ (b:ℝ)^n) hx.2])
  have hp' : 0 < x := by linarith [hx.1]
  rw [← log_pow, ← log_mul hp'.ne' (by positivity)]
  refine (log_diff (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hu : |x*(b:ℝ)^n - a - U| ≤ 1/(b:ℝ)^m := (le_div_iff₀ (by positivity)).mpr (code_separates hc)
  rw [abs_sub_comm,← sub_sub]
  refine hu.trans ?_
  rw [one_div,← exp_log (by positivity : 0 < (b:ℝ)^m),← exp_neg, exp_le_exp,log_pow]
  have h₁ := one_sub_inv_le_log_of_pos hb₀
  have h₂ : (b:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; linarith
  linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ log b by linarith) (Nat.cast_nonneg (α := ℝ) m)]

private theorem tracked_gap {s d n : ℕ} (hn : 1 ≤ log d) (hn' : log d ≤ n)
    {S : Finset ℕ} (hs : S ⊆ Icc s (s+d)) {p : ℕ → ℝ} {c e : ℝ} (h : Tracks S p c e)
    (he : e ≤ exp (-((4+2*logFactor)*n))) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
    exp (-((4+2*logFactor)*n)) ≤ |p j - p i| := by
  have hd : j-i ≤ d := by have := mem_Icc.mp (hs hi); have := mem_Icc.mp (hs hj); omega
  have hx := ratio_log_gap hij hd one_pos one_pos
    (one_lt_pow₀ (by decide : 1 < (3:ℕ)) (Nat.sub_pos_of_lt hij).ne') le_rfl (by simp) (by simp)
  simp only [Nat.cast_one, log_one, sub_self,add_zero] at hx
  have hu : 6 * exp (-((4+2*logFactor)*n)) ≤ exp (-(logFactor*(1+log d))) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by norm_num) (exp_pos _).ne',
      log_exp, log_exp]
    have h6 : log 6 ≤ 4 := by
      rw [show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
        log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith [logFactor_pos,mul_le_mul_of_nonneg_left hn' logFactor_pos.le]
  rw [mul_one] at hx
  have hi' := abs_le.mp (h i hi)
  have hj' := abs_le.mp (h j hj)
  have hv := abs_le.mp (le_refl |p j-p i|)
  by_contra! hl
  apply hx.not_ge
  refine le_trans ?_ hu
  have ht : |log (ratio j) - log (ratio i)| ≤ 3 * exp (-((4+2*logFactor)*n)) :=
    abs_le.mpr (by constructor <;> linarith [hi'.1,hi'.2,hj'.1,hj'.2,hv.1,hv.2])
  linarith

theorem shared_shifts {S : Finset ℕ} {s d n m : ℕ} (hs : S ⊆ Icc s (s+d))
    (hd : 3 ≤ log d) (hn : log d ≤ n) (hm : 8 * exp (-(m:ℝ)/2) ≤ exp (-((4+2*logFactor)*n)))
    (x : ℕ → ℝ) (hx : ∀ i ∈ S, x i ∈ Set.Icc (1/3:ℝ) 1)
    (hc : ∀ i ∈ S, ∀ j ∈ S, blockCode n m i (x i) = blockCode n m j (x j)) :
    ∃ (a b : ℕ → ℤ) (X Y c : ℝ), ShiftData S n a b X Y ∧
      Tracks S (shiftLog a b X Y) c (8 * exp (-(m:ℝ)/2)) := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    exact ⟨0,0,0,0,0,⟨by simp,by simp,by simp⟩,by simp [Tracks]⟩
  obtain ⟨t,ht⟩ := h
  let y (i) := ratio i * x i
  let a (i) := round (x i * 3^n)
  let b (i) := round (y i * 4^n)
  let X := x t * 3^n - a t
  let Y := y t * 4^n - b t
  let c := (n:ℝ) * (log 4 - log 3)
  have hn' : 3 ≤ n := by exact_mod_cast hd.trans hn
  have h₃ (i) (hi : i ∈ S) := coordinate (by decide : 3 ≤ 3) (by decide) hn'
    (show x i ∈ Set.Icc (1/12:ℝ) 1 from ⟨by linarith [(hx i hi).1],(hx i hi).2⟩)
    (Prod.mk.inj (hc i hi t ht)).1
  have hy (i) (hi : i ∈ S) : y i ∈ Set.Icc (1/12:ℝ) 1 := by
    obtain ⟨hr,hu⟩ := ratio_bounds i
    obtain ⟨hl,hx'⟩ := hx i hi
    unfold y
    constructor <;> nlinarith
  have h₄ (i) (hi : i ∈ S) := coordinate (by decide : 3 ≤ 4) le_rfl hn' (hy i hi)
    (Prod.mk.inj (hc i hi t ht)).2
  have hp : Tracks S (shiftLog a b X Y) c (8 * exp (-(m:ℝ)/2)) := by
    intro i hi
    have ha : |log (a i + X) - (log (x i) + n*log 3)| ≤ 4*exp (-(m:ℝ)/2) := by
      simpa [a,X] using (h₃ i hi).2.2
    have hb : |log (b i + Y) - (log (y i) + n*log 4)| ≤ 4*exp (-(m:ℝ)/2) := by
      simpa [b,Y] using (h₄ i hi).2.2
    have he : log (y i) = log (ratio i) + log (x i) :=
      log_mul (by linarith [(ratio_bounds i).1]) (by linarith [(hx i hi).1])
    rw [he] at hb
    unfold shiftLog c
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2])
  refine ⟨a,b,X,Y,c,⟨?_,?_,fun _ hi _ hj hij =>
    tracked_gap (by linarith) hn hs hp hm hi hj hij⟩,hp⟩
  · exact ⟨(abs_sub_round _).trans (by norm_num),(abs_sub_round _).trans (by norm_num)⟩
  · intro i hi
    simpa [a,b,X,Y] using And.intro (h₃ i hi).1
      ⟨(h₄ i hi).1,(h₃ i hi).2.1,(h₄ i hi).2.1⟩

/-! ## How much precision is needed in the shared block?

First fix the number of factors. The precision must then be fixed
before choosing the upper bound on n / log d. Only the allowed size
of the integer vectors depends on that upper bound.
-/

def ShiftEncoding : Prop :=
  ∀ h : ℕ, 0 < h → ∃ B : ℝ, 0 < B ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (S.card:ℝ) ≤ 2 * exp n →
    ∀ (a b : ℕ → ℤ) (X Y : ℝ), ShiftData S n a b X Y →
    ∃ U ⊆ S, (S.card:ℝ) ≤ U.card * exp (ε*n) ∧
      ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v U ∧
      (∀ i ∈ U, (boxSize (v i):ℝ) ≤ exp (ε*n)) ∧
      ∀ f g : Fin h → ℕ, (∀ j, f j ∈ U) → (∀ j, g j ∈ U) →
        |(∑ j, shiftLog a b X Y (f j)) - ∑ j, shiftLog a b X Y (g j)| ≤ exp (-(B*n)) →
        ∀ k, ∑ j, v (f j) k = ∑ j, v (g j) k

private theorem precision {B : ℝ} {T n : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ T)
    {a : ℝ} (ha : 1 ≤ a) (hm : 2*(a+B)+1 ≤ T) :
    a * exp (-(↑(T*n-n:ℕ):ℝ)/2) ≤ exp (-(B*n)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by linarith) (exp_pos _).ne',
    log_exp,log_exp,Nat.cast_sub (Nat.le_mul_of_pos_left _ ht),Nat.cast_mul]
  nlinarith [log_le_sub_one_of_pos (by linarith : 0 < a),
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) n)]

theorem ShiftEncoding.fibers (he : ShiftEncoding) : FiberCount := by
  intro η hη
  obtain ⟨h,hh⟩ := exists_nat_gt (12/η)
  have hh' : 0 < h := Nat.cast_pos.mp ((by positivity : 0 < 12/η).trans hh)
  obtain ⟨B,hB,hb⟩ := he h hh'
  obtain ⟨T,hT⟩ := exists_nat_gt (2*(16*h + B + 4 + 2*logFactor)+1)
  have hf := logFactor_pos
  have ht : 1 ≤ T := by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) h] : (1:ℝ) ≤ T)
  refine ⟨T,ht,fun C hC => ?_⟩
  let ε := η/(2*(h+2)*C)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb ε hε)
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop h,hl.eventually_ge_atTop 3,
    hl.eventually_ge_atTop (N:ℝ)] with d hd hu hd' hn₀
  intro s n hn hmax S hs x hx hsame
  change 3 ≤ log d at hd'
  change (N:ℝ) ≤ log d at hn₀
  have hn' : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have hm := precision (B := 4 + 2*logFactor) hn' ht (by norm_num : (1:ℝ) ≤ 8)
    (by linarith [show (1:ℝ) ≤ h by exact_mod_cast hh'])
  obtain ⟨a,b,X,Y,c,hdata,hp⟩ := shared_shifts hs hd' hn hm x hx hsame
  have hs' : (S.card:ℝ) ≤ 2*exp n := by
    have h := card_le_card hs
    rw [Nat.card_Icc] at h
    have hu : (S.card:ℝ) ≤ 2*d := by exact_mod_cast (show S.card ≤ 2*d by omega)
    exact hu.trans (mul_le_mul_of_nonneg_left
      ((log_le_iff_le_exp (by positivity : 0 < (d:ℝ))).mp hn) (by norm_num))
  obtain ⟨U,hU,hl',k,v,hi,hw,hr⟩ := hN n (Nat.cast_le.mp (hn₀.trans hn)) S hs' a b X Y hdata
  have hv : Preserves U h v := by
    intro f g h₁ h₂ hv
    apply hr f g h₁ h₂
    refine (hp.sum f g (fun j => hU (h₁ j)) (fun j => hU (h₂ j)) hv).trans ?_
    rw [← mul_assoc,show (2:ℝ)*h*8 = 16*h by ring]
    exact precision hn' ht (by linarith [show (1:ℝ) ≤ h by exact_mod_cast hh']) (by linarith)
  have hg : Encoded S h (ε*n) (ε*n) := ⟨U,hU,hl',k,v,hi,hw,hv⟩
  refine (hg.bound hs hd hh' hu).trans (exp_le_exp.mpr ?_)
  have h₁ : 6*log d/h ≤ η/2*log d := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hh).le (log_natCast_nonneg d)]
  have h₂ : (h+2)*ε*n ≤ η/2*log d := by
    refine (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ (h+2)*ε)).trans_eq ?_
    unfold ε
    field_simp
  linarith

end Erdos125
