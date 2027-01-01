module

public import Solution.Moments

/-! # Denominator levels and counting estimates -/

@[expose] public section
noncomputable section
namespace Erdos125

/-!
## Grouping frequencies by reduced denominator

The modulus 3^m suffices when 4^n ≤ 3^m. Frequencies with numerator
divisible by three occur already at the previous level. The others have
reduced denominator 3^m.
-/
open Finset

def level (j n : ℕ) : ℝ :=
  ∑ a ∈ range (3^j) with ¬3 ∣ a, mass j n a

private theorem mass_cancel (j n a : ℕ) : mass (j+1) n (3*a) = mass j n a := by
  have e : ((↑(3*a) : ℝ) / 3^(j+1)) = (a:ℝ) / 3^j := by
    push_cast
    rw [pow_succ']
    field_simp
  have c : weight a = 1 := by
    rw [weight, mul_comm, Real.cos_nat_mul_pi, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [mass, e, product, prod_range_succ (n := j),
    Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity : (3:ℝ)^j ≠ 0), c, mul_one]

theorem total_succ (j n : ℕ) : total (j+1) n = total j n + level (j+1) n := by
  unfold total level
  rw [← sum_filter_add_sum_filter_not (range (3^(j+1))) (fun a => 3 ∣ a)]
  congr 1
  symm
  refine sum_bij (fun a _ => 3*a) ?_ ?_ ?_ (fun a _ => (mass_cancel j n a).symm)
  · simp only [mem_range, mem_filter, pow_succ']
    exact fun a ha => ⟨by omega, dvd_mul_right 3 a⟩
  · intro a _ b _ hab
    omega
  · simp only [mem_filter, mem_range, pow_succ']
    rintro b ⟨hb, a, rfl⟩
    exact ⟨a, by omega, rfl⟩

theorem total_eq (m n : ℕ) : total m n = 1 + ∑ j ∈ range m, level (j+1) n := by
  induction m with
  | zero => simp [total, mass, product, weight]
  | succ m ih => rw [total_succ, ih, sum_range_succ, add_assoc]

def cutoff (m : ℕ) := m * (8 * (Nat.log 2 m + 4))

/-- Contribution from denominators above the mixing range. -/
def tail (m n : ℕ) : ℝ :=
  ∑ i ∈ range m with n < cutoff (i+1), level (i+1) n

theorem tail_le_total (m n : ℕ) : tail m n ≤ total m n := by
  rw [total_eq]
  refine le_add_of_nonneg_of_le (by norm_num) ?_
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro i _ _
  exact sum_nonneg fun _ _ => mul_nonneg (product_nonneg ..) (product_nonneg ..)

/-- A uniform normalized collision bound on an unbounded sequence of grids. -/
def CollisionBound : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ m n : ℕ,
    L ≤ 3 ^ m + 4 ^ n ∧ (3 ^ m + 4 ^ n) * collisions m n ≤ K * 4 ^ (m + n)

/-! ## Counts at all sufficiently large scales -/

open Filter

/-- A quantitative bound with a fixed positive saving in the exponent. -/
theorem matched_count :
    ∀ᶠ m : ℕ in atTop, (3:ℝ)^m / Real.exp (powerCost m) ≤
      (sumset ∩ Set.Iio (3^m)).ncard := by
  filter_upwards [volume_power] with m h
  have ht := h 0
  rw [volume_zero_start] at ht
  exact (div_le_iff₀ (Real.exp_pos _)).mpr
    ((matched_support m).trans (mul_le_mul_of_nonneg_left ht (by positivity)))

/-- Every exponent below one holds at all sufficiently large cutoffs. -/
theorem near_linear {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1-ε) ≤ (sumset ∩ Set.Iio N).ncard := by
  have hb : (1:ℕ) < 3 := by decide
  have ht : Tendsto (Nat.log 3) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (3^j)] with N h
    exact Nat.le_log_of_pow_le hb h
  let C := Real.log 3 + (2 + 2*momentConstant)
  have hp := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  have hpow := (tendsto_rpow_atTop saving_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 3, ht.eventually matched_count,
    ht.eventually (hpow.eventually (eventually_ge_atTop (C/(ε*Real.log 3))))] with N hn hm h
  let m := Nat.log 3 N
  have hm' : 1 ≤ m := Nat.le_log_of_pow_le hb (by simpa)
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have lo : 3^m ≤ N := Nat.pow_log_le_self _ (by omega)
  have he : 3 * Real.exp (powerCost m) ≤ (N:ℝ)^ε := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (by positivity),Real.log_exp,Real.log_rpow (by positivity)]
    have hl := Real.log_le_log (by positivity : (0:ℝ) < 3^m)
      (by exact_mod_cast lo : (3:ℝ)^m ≤ N)
    rw [Real.log_pow] at hl
    have hx : C ≤ (m:ℝ)^saving * (ε*Real.log 3) := (div_le_iff₀ (by positivity)).mp h
    calc
      _ ≤ C * (m:ℝ)^(1-saving) := by
        unfold C powerCost
        rw [add_mul (Real.log 3)]
        exact add_le_add (le_mul_of_one_le_right hp.le
          (Real.one_le_rpow hm₁ (show 0 ≤ 1-saving by linarith [saving_le]))) le_rfl
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (m:ℝ)^(1-saving))
        rw [mul_right_comm,← Real.rpow_add (by positivity : (0:ℝ) < m),
          show saving + (1-saving) = 1 by ring, Real.rpow_one] at hh
        linarith only [hh,mul_le_mul_of_nonneg_left hl hε.le]
  have hc := Set.ncard_le_ncard
    (Set.inter_subset_inter (Set.Subset.refl sumset) (Set.Iio_subset_Iio lo))
    ((Set.finite_Iio N).inter_of_right sumset)
  have h₁ : (3:ℝ)^m ≤ ((sumset ∩ Set.Iio N).ncard:ℝ) * Real.exp (powerCost m) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hm.trans (by exact_mod_cast hc))
  have hi : (N:ℝ) ≤ 3 * 3^m := by
    have hh := Nat.lt_pow_succ_log_self hb N
    rw [pow_succ'] at hh
    exact_mod_cast hh.le
  rw [Real.rpow_sub (by positivity), Real.rpow_one, div_le_iff₀ (by positivity)]
  refine hi.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Erdos125
