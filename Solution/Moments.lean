module

public import Solution.DigitCosts
public import Solution.Logarithms

/-! # A power saving for the tilted sum -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Exact mass of a softened product on its own grid -/

def mask (b n : ℕ) (x : ℝ) := exp (-cost b n x)

theorem mask_pos (b n : ℕ) (x : ℝ) : 0 < mask b n x := exp_pos _

theorem mask_prod (b n : ℕ) (x : ℝ) :
    mask b n x = ∏ i ∈ range n, soft (x*b^i) := by
  simp [mask, cost, exp_sum, exp_log (soft_pos _)]

theorem mask_anti {m n : ℕ} (h : m ≤ n) (b : ℕ) (x : ℝ) :
    mask b n x ≤ mask b m x := by
  rw [mask, mask, exp_le_exp, neg_le_neg_iff]
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro i _ _
  apply neg_nonneg.mpr
  exact log_nonpos (soft_pos _).le (by
    unfold soft
    linarith [show weight (x*(b:ℝ)^i) ≤ 1 from cos_sq_le_one _])

theorem mask_add (b n k : ℕ) (x : ℝ) :
    mask b (n+k) x = mask b n x * mask b k (x*b^n) := by
  simp only [mask_prod, prod_range_add, pow_add, mul_assoc]

private theorem soft_period (x : ℝ) (d : ℕ) : soft (x+d) = soft x := by
  unfold soft weight
  rw [mul_add, mul_comm π (d:ℝ), cos_add_nat_mul_pi, mul_pow, ← pow_mul,
    Nat.mul_comm d 2, pow_mul]
  norm_num

private theorem mask_period (b k d : ℕ) (x : ℝ) : mask b k (x+d) = mask b k x := by
  rw [mask_prod, mask_prod]
  apply prod_congr rfl
  intro i _
  simpa only [Nat.cast_mul,Nat.cast_pow,add_mul] using soft_period (x*b^i) (d*b^i)

private theorem soft_step {b : ℕ} (hb : b = 3 ∨ b = 4) (x : ℝ) :
    ∑ j ∈ range b, soft (x + j / (b:ℝ)) = b * (51/100:ℝ) := by
  have hs (y : ℝ) : soft y = (51+49*cos (2*(π*y)))/100 := by
    rw [soft, weight, cos_two_mul]
    ring
  rcases hb with rfl|rfl
  · norm_num [sum_range_succ]
    have h := soft_period (x-1/3) 1
    norm_num at h
    rw [show x-1/3+1 = x+2/3 by ring] at h
    rw [h, hs, hs, hs, show 2*(π*(x+1/3)) = 2*(π*x)+2*(π/3) by ring,
      show 2*(π*(x-1/3)) = 2*(π*x)-2*(π/3) by ring, cos_add, cos_sub,
      cos_two_mul (π/3), cos_pi_div_three]
    ring
  · have half (y : ℝ) : soft y + soft (y+1/2) = 102/100 := by
      rw [hs, hs, show 2*(π*(y+1/2)) = 2*(π*y)+π by ring, cos_add_pi]
      ring
    norm_num [sum_range_succ]
    have h := half (x+1/4)
    rw [show x+1/4+1/2 = x+3/4 by ring] at h
    linarith [half x]

theorem mask_sum {b : ℕ} (hb : b = 3 ∨ b = 4) (n : ℕ) :
    ∑ a ∈ range (b^n), mask b n (a / (b:ℝ)^n) = (b * (51/100:ℝ))^n := by
  have hpos : 0 < b := by omega
  induction n with
  | zero => simp [mask, cost]
  | succ n ih =>
    have split (f : ℕ → ℝ) :
        ∑ a ∈ range (b^(n+1)), f a =
        ∑ j ∈ range b, ∑ i ∈ range (b^n), f (j*b^n+i) := by
      simpa only [Nat.zero_mul, Nat.Ico_zero_eq_range, pow_succ'] using
        sum_blocks f 0 b (b^n) (Nat.zero_le _)
    rw [split, sum_comm, pow_succ' (_ * (51/100:ℝ)), ← ih, mul_sum]
    apply sum_congr rfl
    intro i _
    have step (j : ℕ) :
        mask b (n+1) (↑(j*b^n+i:ℕ) / (b:ℝ)^(n+1)) =
        soft (i / (b:ℝ)^(n+1) + j/b) * mask b n (i / (b:ℝ)^n) := by
      have he : ↑(j*b^n+i:ℕ) / (b:ℝ)^(n+1) = i / (b:ℝ)^(n+1) + j/b := by
        push_cast
        rw [pow_succ]; field_simp; ring
      rw [he, Nat.add_comm n 1, mask_add, Nat.add_comm 1 n, pow_one,
        show (i / (b:ℝ)^(n+1) + j/b) * b = i / (b:ℝ)^n + j by rw [pow_succ]; field_simp,
        mask_period, mask_prod b 1]
      simp
    simp_rw [step, ← sum_mul, soft_step hb]

/-! ## Average tilted partition sum at a separated scale -/

theorem mask_shift {b n : ℕ} (hb : 2 ≤ b) {x y : ℝ} (h : |x-y| * b^n ≤ 1) :
    mask b n x ≤ exp (49*π) * mask b n y := by
  rw [mask, mask, ← exp_add, exp_le_exp]
  have he := cost_variation hb n y x
  rw [abs_sub_comm] at he
  linarith [mul_le_mul_of_nonneg_left h pi_pos.le]

private theorem mask_point (s n a : ℕ) :
    mask 4 (span s n) (ratio s * (a/3^n)) ≤ exp (49*π) *
      mask 4 (width n) (⌊point n a s⌋₊ / (4:ℝ)^width n) := by
  refine (mask_anti (span_ge s n) ..).trans (mask_shift (by decide) ?_)
  have he : ratio s * (a/3^n) = point n a s / 4^width n := by
    unfold point ratio
    field_simp
  have hp : 0 ≤ point n a s := by unfold point ratio; positivity
  push_cast
  rw [he, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4^width n),
    div_mul_cancel₀ _ (by positivity), abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hp))]
  linarith [Nat.lt_floor_add_one (point n a s)]

private theorem mask_rate (n : ℕ) :
    (3 * (51/100:ℝ))^n * (51/100:ℝ)^width n ≤ 2 * (19/20:ℝ)^n := by
  have hw : width n ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
    ((width_le n).trans (Nat.pow_le_pow_left (by decide) _))
  have h := mul_le_mul_of_nonneg_right (rate n) (by positivity :
    0 ≤ (51/50:ℝ)^n * (51/100:ℝ)^width n)
  calc
    _ = (3/2:ℝ)^n * ((51/50:ℝ)^n * (51/100:ℝ)^width n) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := h
    _ = 2 * ((9/10:ℝ)^n * (51/50:ℝ)^n * (51/50:ℝ)^width n) := by
      rw [show (51/50:ℝ)^width n = 2^width n * (51/100:ℝ)^width n by
        rw [← mul_pow]; norm_num]
      ring
    _ ≤ 2 * ((9/10:ℝ)^n * (51/50:ℝ)^n * (51/50:ℝ)^n) := by
      gcongr; norm_num
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow]
      gcongr; norm_num

theorem partition_sum {M n : ℕ} (hs : Spaced M) (hn : 0 < n) (hm : 3^n ≤ M) (S : ℕ) :
    ∑ i ∈ range M, partition (S+i) n ≤ 386 * exp (49*π) * M * (19/20:ℝ)^n := by
  let w := width n
  let g (a : ℕ) := mask 4 w (a / (4:ℝ)^w)
  let B := 193 * M * (51/100:ℝ)^w
  have hq (a : ℕ) (ha : a ∈ nodes n) :
      ∑ i ∈ range M, g ⌊point n a (S+i)⌋₊ ≤ B := by
    refine (samples g (fun _ => (mask_pos ..).le) hs hn hm ha S).trans ?_
    have h : (4:ℝ)^w ≤ M := by exact_mod_cast (width_le n).trans hm
    have he := mask_sum (by decide : (4:ℕ) = 3 ∨ 4 = 4) w
    push_cast at he
    rw [show ∑ j ∈ range (4^width n), g j = _ from he, mul_pow, ← mul_assoc]
    unfold B
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    change (192*M/(4:ℝ)^w+1)*4^w ≤ _
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  unfold partition
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ nodes n, mask 3 n (a/3^n) * (exp (49*π) * B) := by
      apply sum_le_sum
      intro a ha
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hq a ha) (exp_pos _).le) (mask_pos ..).le)
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro i _
      rw [expense, neg_add, exp_add]
      exact mul_le_mul_of_nonneg_left (mask_point ..) (exp_pos _).le
    _ ≤ (3 * (51/100:ℝ))^n * (exp (49*π) * B) := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold B; positivity)
      refine (sum_le_sum_of_subset_of_nonneg (t := range (3^n))
        (fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun _ _ _ => (mask_pos ..).le)).trans_eq ?_
      simpa using mask_sum (by decide : (3:ℕ) = 3 ∨ 3 = 4) n
    _ ≤ _ := by
      unfold B w
      linarith [mul_le_mul_of_nonneg_right (mask_rate n)
        (show 0 ≤ exp (49*π) * M by positivity)]

/-! ## Translation and subdivision for the tilted partition sum -/

private theorem Peaks.soft_mul {h : ℕ} {f : ℝ → ℝ} (hf : Peaks h f) (v : ℝ) :
    Peaks h (fun x => f x * soft (x*v)) := by
  intro z u
  have eq (x : ℝ) : f x * soft (x*v) * cos (u*x) =
      (f x * cos (u*x) + 49 * (f x * weight (x*v) * cos (u*x)))/50 := by
    unfold soft
    ring
  simp only [triangle, eq, ← sum_div, sum_add_distrib, ← mul_sum]
  have ha := hf z u
  have hb := hf.step v z u
  unfold triangle at ha hb
  linarith

private theorem Peaks.mask_mul {h : ℕ} {f : ℝ → ℝ} (hf : Peaks h f) (b k : ℕ) (a : ℝ) :
    Peaks h (fun x => f x * mask b k (x*a)) := by
  induction k with
  | zero => simpa [mask_prod] using hf
  | succ k ih =>
    simp only [mask_prod, prod_range_succ, ← mul_assoc]
    simpa only [mask_prod, ← mul_assoc] using ih.soft_mul (a*b^k)

def tilted (s n : ℕ) := ∑ i ∈ range (3^n), paired mask s n i

theorem paired_mask_pos (s n : ℕ) (x : ℝ) : 0 < paired mask s n x :=
  mul_pos (mask_pos ..) (mask_pos ..)

theorem paired_mask_le (s n : ℕ) (x : ℝ) : paired mask s n x ≤ 1 := by
  have hu (b k : ℕ) (y : ℝ) : mask b k y ≤ 1 := by
    simpa [mask_prod] using mask_anti (Nat.zero_le k) b y
  exact (mul_le_of_le_one_left (mask_pos ..).le (hu ..)).trans (hu ..)

theorem partition_eq (s n : ℕ) :
    partition s n = ∑ i ∈ nodes n, paired mask s n i := by
  simp only [partition, expense, neg_add, exp_add, paired, mask, mul_div_assoc]

theorem partition_nonneg (s n : ℕ) : 0 ≤ partition s n :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem partition_le_tilted (s n : ℕ) : partition s n ≤ tilted s n := by
  rw [partition_eq]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
    fun _ _ _ => (paired_mask_pos ..).le

theorem translate_mask (s n : ℕ) (z : ℝ) :
    ∑ i ∈ range (3^n), paired mask s n (z+i) ≤ 4 * tilted s n := by
  have he (x : ℝ) : paired mask s n (-x) = paired mask s n x := by
    simp [paired, mask_prod, soft, weight, neg_div]
  have hp : Peaks (3^n) (paired mask s n) := by
    change Peaks _ (fun x => paired mask s n x)
    simpa only [one_mul, paired, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      ((peaks_one (3^n)).mask_mul 3 n ((3:ℝ)^n)⁻¹).mask_mul 4 (span s n)
        (ratio s * ((3:ℝ)^n)⁻¹)
  exact hp.translate (fun _ => (paired_mask_pos ..).le) he z

private theorem vary_pair {s k a : ℕ} {x : ℝ} (hx : |x-a| ≤ 1) :
    paired mask s k x ≤ exp (98*π) * paired mask s k a := by
  have ht : |x/3^k - a/3^k| * (3:ℝ)^k ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^k),
      div_mul_cancel₀ _ (by positivity)]
    exact hx
  have hr : 0 < ratio s := by linarith [(ratio_bounds s).1]
  have hf : |ratio s*x/3^k - ratio s*a/3^k| * (4:ℝ)^span s k ≤ 1 := by
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hr,
      abs_of_pos (by positivity : 0 < (3:ℝ)^k)]
    convert (mul_le_of_le_one_left (abs_nonneg _) (ratio_bounds (s+k)).2).trans hx using 1
    rw [← ratio_shift]
    ring
  unfold paired
  refine (mul_le_mul (mask_shift (by decide : 2 ≤ 3) ht)
    (mask_shift (by decide : 2 ≤ 4) hf) (mask_pos ..).le
    (mul_nonneg (exp_pos _).le (mask_pos ..).le)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, show 49*π + 49*π = 98*π by ring]

theorem partition_step (s k h : ℕ) (hk : 0 < k) :
    partition s (k+h) ≤ 4 * exp (98*π) * partition s k * tilted (s+k) h := by
  rw [partition_eq, partition_eq, nodes, show k+h-1 = k-1+h by omega,
    pow_add, pow_add, sum_blocks _ _ _ _ (Nat.pow_le_pow_right (by decide) (by omega)),
    mul_sum, sum_mul]
  apply sum_le_sum
  intro a _
  have hv := mul_le_mul_of_nonneg_left (translate_mask (s+k) h (↑(a*3^h:ℕ)))
    (show 0 ≤ exp (98*π) * paired mask s k a from
      mul_nonneg (exp_pos _).le (paired_mask_pos ..).le)
  refine le_trans ?_ (hv.trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have ht : (i:ℝ) < 3^h := by exact_mod_cast mem_range.mp hi
  have hx : |(↑(a*3^h+i:ℕ):ℝ)/3^h - a| ≤ 1 := by
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ (by positivity), add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
    simpa using (div_le_iff₀ (by positivity : 0 < (3:ℝ)^h)).mpr (by simpa using ht.le :
      (i:ℝ) ≤ 1*3^h)
  rw [paired_split mask_add, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (vary_pair hx) (paired_mask_pos ..).le

/-! ## Tiling by intervals of a fixed length -/

theorem tiled {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {M : ℕ} (hM : 0 < M)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ S, ∑ i ∈ range M, f (S+i) ≤ M*A) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ (n+M)*A := by
  have full (k : ℕ) : ∑ i ∈ range (k*M), f i ≤ ↑(k*M:ℕ)*A := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.cast_add, add_mul]
      exact add_le_add ih (h (k*M))
  have hl := Nat.lt_mul_div_succ n hM
  rw [Nat.mul_comm M] at hl
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hl.le) fun _ _ _ => hf _).trans
    ((full _).trans (mul_le_mul_of_nonneg_right ?_ ha))
  rw [Nat.succ_mul, Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (Nat.div_mul_le_self ..)) le_rfl

/-! ## Bounding the log moment by a sum of short partition sums -/

private theorem central (s n : ℕ) :
    tilted s (n+1) ≤ tilted (s+1) n + partition s (n+1) := by
  rw [tilted, ← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.le_succ n)), partition_eq, nodes, Nat.add_sub_cancel]
  refine add_le_add ?_ le_rfl
  apply sum_le_sum
  intro i _
  rw [Nat.add_comm n 1, paired_split mask_add]
  exact mul_le_of_le_one_left (paired_mask_pos ..).le (paired_mask_le ..)

def distortion := 4 * exp (98*π)

theorem distortion_pos : 0 < distortion := by unfold distortion; positivity

theorem tilted_bound {k : ℕ} (hk : 0 < k) (s n : ℕ) :
    tilted s n ≤ exp (k*log 3 + distortion * ∑ i ∈ range n, partition (s+i) k) := by
  have hd := distortion_pos
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hn : n < k
    · have ht : tilted s n ≤ (3:ℝ)^n := by
        simpa [tilted] using sum_le_sum (s := range (3^n)) fun i _ => paired_mask_le s n i
      refine ht.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn.le).trans ?_)
      rw [← log_pow, exp_add, exp_log (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg hd.le
        (sum_nonneg fun _ _ => partition_nonneg ..)))
    have hn' : k ≤ n := by omega
    let B := exp (k*log 3 + distortion * ∑ i ∈ range (n-1), partition (s+1+i) k)
    have later (d : ℕ) (hd' : 1 ≤ d) (hu : d ≤ n) : tilted (s+d) (n-d) ≤ B := by
      refine (ih (n-d) (by omega) _).trans (exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ?_ hd.le)))
      apply sum_le_sum_of_injOn (fun i => d-1+i)
      · exact (add_right_injective _).injOn
      · refine image_subset_iff.mpr ?_
        intro i hi
        exact mem_range.mpr (by have := mem_range.mp hi; omega)
      · intro i _
        exact le_of_eq (congrArg (fun j => partition j k) (by omega))
      · exact fun _ _ _ => partition_nonneg ..
    have hh := central s (n-1)
    rw [Nat.sub_add_cancel (by omega)] at hh
    have ht := partition_step s k (n-k) hk
    rw [Nat.add_sub_of_le hn'] at ht
    have hs : ∑ i ∈ range n, partition (s+i) k =
        (∑ i ∈ range (n-1), partition (s+1+i) k) + partition s k := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [sum_range_succ']
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [hs, mul_add, ← add_assoc, exp_add]
    refine hh.trans ((add_le_add (later 1 le_rfl (by omega)) (ht.trans
      (mul_le_mul_of_nonneg_left (later k hk hn') (mul_nonneg hd.le (partition_nonneg ..))))).trans ?_)
    change B + distortion * partition s k * B ≤ B * exp (distortion * partition s k)
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (distortion * partition s k))
      (show 0 ≤ B by unfold B; positivity)]

def momentConstant := distortion * (386 * exp (49*π))

theorem tilted_samples {M k : ℕ} (hs : Spaced M) (hk : 1 ≤ k) (hm : 3^k ≤ M) (s n : ℕ) :
    tilted s n ≤ exp (k*log 3 + momentConstant * (n+M) * (19/20:ℝ)^k) := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hm
  let A := 386 * exp (49*π) * (19/20:ℝ)^k
  have hu (S : ℕ) : ∑ i ∈ range M, partition (s+(S+i)) k ≤ M*A := by
    simp_rw [← Nat.add_assoc]
    exact (partition_sum hs hk hm (s+S)).trans_eq (by unfold A; ring)
  have ht := tiled (f := fun i => partition (s+i) k) (fun _ => partition_nonneg ..)
    hM (show 0 ≤ A by unfold A; positivity) hu n
  refine (tilted_bound hk s n).trans (exp_le_exp.mpr (add_le_add le_rfl ?_))
  exact (mul_le_mul_of_nonneg_left ht distortion_pos.le).trans_eq
    (by unfold A momentConstant; ring)

/-! ## A uniform power saving in the log moment -/

def saving := log (20/19) / (2 * denominatorConstant)

theorem saving_pos : 0 < saving :=
  div_pos (log_pos (by norm_num)) (mul_pos (by norm_num) denominator_pos)

theorem saving_le : saving ≤ 1/2 := by
  rw [saving, div_le_iff₀ (mul_pos (by norm_num) denominator_pos)]
  unfold denominatorConstant
  linarith [logFactor_pos, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20/19)]

def powerCost (n : ℕ) := (2 + 2 * momentConstant) * (n:ℝ)^(1-saving)

private theorem scale_for_moment {n : ℕ} (hn : 0 < n)
    (ht : 2 * denominatorConstant ≤ log n) :
    ∃ M k : ℕ, M ≤ n ∧ Spaced M ∧ 1 ≤ k ∧ 3^k ≤ M ∧
      (n:ℝ)^saving * (19/20:ℝ)^k ≤ 1 := by
  obtain ⟨M,hm,hM,hs,hu⟩ := find_scale hn
  let k := Nat.log 3 M
  have hd := denominator_pos
  have hk : 1 ≤ k := by
    by_contra! h
    change log n ≤ denominatorConstant * ((k:ℝ)+1) at hu
    rw [show k = 0 by omega, Nat.cast_zero] at hu
    linarith
  refine ⟨M,k,hM,hs,hk,Nat.pow_log_le_self _ hm.ne',?_⟩
  have hb : log n ≤ (k:ℝ) * (2 * denominatorConstant) := by
    change log n ≤ denominatorConstant * ((k:ℝ)+1) at hu
    nlinarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have he : (n:ℝ)^saving ≤ (20/19:ℝ)^k := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity), log_pow,
      saving, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hb (log_pos (by norm_num : (1:ℝ) < 20/19)).le]
  refine (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ (19/20)^k)).trans ?_
  rw [← mul_pow]
  norm_num

theorem tilted_power :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, tilted s n ≤ exp (powerCost n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop
    (2 * denominatorConstant))] with n hn hlog
  intro s
  obtain ⟨M,k,hM,hs,hk,hm,he⟩ := scale_for_moment hn hlog
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := log_le_log (by positivity : (0:ℝ) < 3^k)
    (by exact_mod_cast hm.trans hM : (3:ℝ)^k ≤ n)
  rw [log_pow] at h₁
  have h₂ : log n ≤ 2*(n:ℝ)^(1-saving) := by
    refine (log_le_rpow_div (by positivity : (0:ℝ) ≤ n) (by norm_num : (0:ℝ) < 1/2)).trans ?_
    rw [div_eq_mul_inv, mul_comm, show ((1:ℝ)/2)⁻¹ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn' (by linarith [saving_le]))
      (by norm_num)
  have h₃ : (n:ℝ) * (19/20:ℝ)^k ≤ (n:ℝ)^(1-saving) := by
    rw [rpow_sub (by positivity), rpow_one, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
  have hc : 0 ≤ momentConstant := by unfold momentConstant distortion; positivity
  refine (tilted_samples hs hk hm s n).trans (exp_le_exp.mpr ?_)
  unfold powerCost
  linarith [mul_le_mul_of_nonneg_left h₃ hc, mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hM) (show 0 ≤ momentConstant * (19/20:ℝ)^k by positivity)]

theorem partition_power :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, partition s n ≤ exp (powerCost n) := by
  filter_upwards [tilted_power] with n h s
  exact (partition_le_tilted ..).trans (h s)

theorem volume_power :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, volume s n ≤ exp (powerCost n) := by
  have hm (b k : ℕ) (x : ℝ) : product b k x ≤ mask b k x := by
    rw [product, mask_prod]
    apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
    intro i _
    unfold soft
    linarith [show weight (x*(b:ℝ)^i) ≤ 1 from cos_sq_le_one _]
  filter_upwards [tilted_power] with n h s
  refine le_trans ?_ (h s)
  exact sum_le_sum fun _ _ => mul_le_mul (hm ..) (hm ..) (product_nonneg ..) (mask_pos ..).le

end Erdos125
