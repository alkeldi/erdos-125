module

public import Solution.Subdivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Sampling and the terminal estimate -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real

/-!
## A uniform bound for sampling a cosine product

On each fine grid cell, telescope the difference from the value at
the left endpoint. Each error term retains the preceding factors,
whose sum on the grid is known exactly.
-/

section

theorem variation (x y : ℝ) : weight x ≤ weight y + π*|x-y| := by
  have h := (le_abs_self _).trans (Real.abs_cos_sub_cos_le (2*(π*x)) (2*(π*y)))
  rw [Real.cos_two_mul, Real.cos_two_mul, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold weight
  linarith

private theorem vary_product (b k : ℕ) (x y : ℝ) :
    product b k x ≤ product b k y +
      ∑ i ∈ range k, π * |x-y| * (b:ℝ)^i * product b i y := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    have hv := variation (x*b^k) (y*b^k)
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ b^k)] at hv
    have he (z : ℝ) : product b (k+1) z = product b k z * weight (z*b^k) :=
      prod_range_succ _ _
    rw [he, he, sum_range_succ]
    have hw : weight (x*b^k) ≤ 1 := cos_sq_le_one _
    have hp := mul_le_mul_of_nonneg_right ih (show 0 ≤ weight (x*b^k) from sq_nonneg _)
    have hn := mul_le_mul_of_nonneg_left hv (product_nonneg b k y)
    have hs := mul_le_of_le_one_right (show 0 ≤ ∑ i ∈ range k,
        π * |x-y| * (b:ℝ)^i * product b i y from
        sum_nonneg fun _ _ => mul_nonneg (by positivity) (product_nonneg ..)) hw
    linarith

def envelope (b k a : ℕ) : ℝ :=
  let y := a / (b:ℝ)^k
  product b k y + ∑ i ∈ range k, (2*π / b^k * b^i) * product b i y

theorem envelope_nonneg (b k a : ℕ) : 0 ≤ envelope b k a :=
  add_nonneg (product_nonneg ..)
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (product_nonneg ..))

theorem envelope_le {b : ℕ} (hb : 0 < b) (k : ℕ) {x : ℝ} {a : ℕ} (h : |x-a| ≤ 2) :
    product b k (x / (b:ℝ)^k) ≤ envelope b k a := by
  refine (vary_product b k _ (a / (b:ℝ)^k)).trans (add_le_add le_rfl ?_)
  apply sum_le_sum
  intro i _
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (product_nonneg ..)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < b^k), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)

theorem envelope_sum {b : ℕ} (hb : 3 ≤ b) (k : ℕ) :
    ∑ a ∈ range (b^k), envelope b k a ≤ (1+4*π) * (b/2:ℝ)^k := by
  have hb' : 1 < b := by omega
  have : NeZero (b^k) := ⟨by positivity⟩
  have hs (i : ℕ) (hi : i ≤ k) :
      ∑ a ∈ range (b^k), product b i (a / (b:ℝ)^k) = (b:ℝ)^k/2^i := by
    simpa using grid_sum hb' (Nat.pow_le_pow_right (by omega) hi)
  simp only [envelope, sum_add_distrib, hs k le_rfl]
  rw [sum_comm]
  have e (i : ℕ) (hi : i ∈ range k) :
      (∑ a ∈ range (b^k), 2*π / (b:ℝ)^k * b^i * product b i (a / (b:ℝ)^k)) =
        2*π*(b/2:ℝ)^i := by
    rw [← mul_sum, hs i (mem_range.mp hi).le, div_pow]
    field_simp
  rw [sum_congr rfl e, ← mul_sum, ← div_pow]
  have hp : 1/2 ≤ (b:ℝ)/2 - 1 := by linarith [show (3:ℝ) ≤ b by exact_mod_cast hb]
  have hu := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ∑ i ∈ range k, ((b:ℝ)/2)^i from sum_nonneg fun _ _ => by positivity)
  rw [geom_sum_mul] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le, Real.pi_pos]

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {D : ℝ}

private theorem cell_count (hD : 0 < D)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ D*|x i - x j|)
    (hx : ∀ i ∈ s, 0 ≤ x i) (a : ℕ) :
    ((s.filter fun i => ⌊x i⌋₊ = a).card : ℝ) ≤ D + 1 := by
  let f (i : ι) := D*(x i - a)
  have bounds (i : ι) (hi : i ∈ s.filter (fun i => ⌊x i⌋₊ = a)) :
      0 ≤ f i ∧ f i < D := by
    obtain ⟨his, he⟩ := mem_filter.mp hi
    have hl := Nat.floor_le (hx i his)
    have hu := Nat.lt_floor_add_one (x i)
    rw [he] at hl hu
    exact ⟨mul_nonneg hD.le (sub_nonneg.mpr hl),
      mul_lt_of_lt_one_right hD (by linarith)⟩
  refine le_trans ?_ (Nat.ceil_lt_add_one (a := D) hD.le).le
  rw [Nat.cast_le, ← card_range ⌈D⌉₊]
  apply card_le_card_of_injOn (fun i => ⌊f i⌋₊)
  · intro i hi
    exact mem_range.mpr ((Nat.floor_lt (bounds i hi).1).mpr
      ((bounds i hi).2.trans_le (Nat.le_ceil D)))
  · intro i hi j hj he
    by_contra hij
    have h := sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
    have h' : |f i - f j| < 1 := by
      have h₁ := Nat.floor_le (bounds i hi).1
      have h₂ := Nat.lt_floor_add_one (f i)
      change ⌊f i⌋₊ = ⌊f j⌋₊ at he
      rw [he] at h₁ h₂
      rw [abs_lt]
      constructor <;> linarith [Nat.floor_le (bounds j hj).1, Nat.lt_floor_add_one (f j)]
    unfold f at h'
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hD] at h'
    exact h'.not_ge h

/-- Count samples in each unit cell before summing the grid weights. -/
theorem sample_grid (r : ℕ) (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) (hD : 0 < D)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ D*|x i - x j|)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i < 4^r) :
    ∑ i ∈ s, g ⌊x i⌋₊ ≤ (D+1) * ∑ a ∈ range (4^r), g a := by
  have hm : ∀ i ∈ s, ⌊x i⌋₊ ∈ range (4^r) := by
    intro i hi
    rw [mem_range, Nat.floor_lt (hx i hi).1]
    push_cast
    exact (hx i hi).2
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  apply sum_le_sum
  intro a _
  have hc := cell_count hD sep (fun i hi => (hx i hi).1) a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (hg a))
  rw [← nsmul_eq_mul, ← sum_const]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

end

/-!
## Sampling the outer cells

At ternary depth l, retain the first floor(log₄(3^l)) base-four
factors. The two scale ratios place the left endpoint of the cell
on the grid of this shorter product.
-/

def point (l a s : ℕ) := (a:ℝ) * ratio l * ratio s

private theorem cell_le (s l a : ℕ) :
    cell s l a ≤ envelope 3 l a * envelope 4 (width l) ⌊point l a s⌋₊ := by
  apply csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨h₁,h₂⟩ := Set.mem_Icc.mp hx
  have hl := ratio_bounds l
  have hs := ratio_bounds s
  have hn : 0 ≤ point l a s := by
    unfold point
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have hd : |x * ratio l * ratio s - ⌊point l a s⌋₊| ≤ 2 := by
    have hb : 0 ≤ ratio l * ratio s := mul_nonneg (by linarith) (by linarith)
    have hu : ratio l * ratio s ≤ 1 :=
      (mul_le_of_le_one_right (by linarith : 0 ≤ ratio l) hs.2).trans hl.2
    have he := mul_le_mul_of_nonneg_right h₁ hb
    have hf := mul_le_mul_of_nonneg_right h₂ hb
    have hleft := Nat.floor_le hn
    have hright := Nat.lt_floor_add_one (point l a s)
    unfold point at *
    rw [abs_le]
    constructor <;> linarith
  refine mul_le_mul (envelope_le (by decide : 0 < 3) l (by rw [abs_le]; constructor <;> linarith))
    ((product_anti (span_ge s l) 4 _).trans ?_) (product_nonneg ..) (envelope_nonneg ..)
  have he : ratio s * x / 3^l = x * ratio l * ratio s / 4^width l := by
    unfold ratio
    field_simp
  rw [he]
  exact envelope_le (by decide) _ hd

theorem samples {M l a : ℕ} (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) (hs : Spaced M) (hl : 0 < l)
    (hm : 3^l ≤ M) (ha : a ∈ Ico (3^(l-1)) (3^l)) (S : ℕ) :
    ∑ i ∈ range M, g ⌊point l a (S+i)⌋₊ ≤
      (192 * M / (4:ℝ)^width l + 1) * ∑ j ∈ range (4^width l), g j := by
  have hm' := lt_of_lt_of_le (by positivity) hm
  have hu : (a:ℝ) < 3^l := by exact_mod_cast (mem_Ico.mp ha).2
  have ha' : (4:ℝ)^width l ≤ 3*a := by
    have he : 4^width l ≤ 3*a := (width_le l).trans (by
      rw [show 3^l = 3*3^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
      exact Nat.mul_le_mul_left _ (mem_Ico.mp ha).1)
    exact_mod_cast he
  have hr := (ratio_bounds l).1
  have hD : 0 < 192 * M / (4:ℝ)^width l := by positivity
  refine sample_grid (width l) (x := fun i => point l a (S+i)) g hg hD ?_ ?_
  · intro i hi j hj hij
    unfold point
    rw [← mul_sub, abs_mul, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg a) (by linarith : 0 ≤ ratio l)), ← mul_assoc]
    refine (hs S i hi j hj hij).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hb : (4:ℝ)^width l ≤ 12*(a*ratio l) := by
      nlinarith [mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg a)]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg M)]
  · intro i _
    have hx := ratio_bounds (S+i)
    have hz : 0 ≤ (a:ℝ) * ratio l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    refine ⟨mul_nonneg hz (by linarith), (mul_le_of_le_one_right hz hx.2).trans_lt ?_⟩
    rw [ratio, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (4^width l)]
    exact mul_lt_mul_of_pos_right hu (by positivity)

def sampleConstant : ℝ := 386 * (1+4*π)^2

theorem rate (l : ℕ) : (3/2:ℝ)^l ≤ 2 * 2^width l * (9/10:ℝ)^l := by
  have hd : (5/3:ℝ)^l ≤ 2 * 2^width l := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← pow_succ', ← pow_mul (2:ℝ),
      Nat.mul_comm (width l+1), pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (5/3:ℝ)^2 ≤ 3) l).trans ?_
    norm_num
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (3^l)).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd (by positivity))
  rw [← mul_pow]
  norm_num

/-- Mean cost of a cut at fixed depth. -/
theorem charge_sum {M l : ℕ} (hs : Spaced M) (hl : 0 < l) (hm : 3^l ≤ M) (S : ℕ) :
    ∑ i ∈ range M, charge (S+i) l ≤ sampleConstant * M * (9/10:ℝ)^l := by
  let B := 192 * M / (4:ℝ)^width l + 1
  let A := (1+4*π) * 2^width l
  have hn : 0 ≤ B*A := by unfold A B; positivity
  refine le_trans (sum_le_sum (s := range M) (fun i _ => charge_le_level (S+i) hl)) ?_
  unfold levelCharge
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ Ico (3^(l-1)) (3^l), envelope 3 l a * (B*A) := by
      apply sum_le_sum
      intro a ha
      have he := envelope_sum (by decide : 3 ≤ 4) (width l)
      norm_num at he
      have hb := (samples (envelope 4 (width l)) (envelope_nonneg 4 _) hs hl hm ha S).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (envelope_nonneg ..))
      rw [mul_sum]
      exact sum_le_sum fun i _ => cell_le ..
    _ ≤ ∑ a ∈ range (3^l), envelope 3 l a * (B*A) :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
        (fun _ _ _ => mul_nonneg (envelope_nonneg ..) hn)
    _ ≤ (1+4*π) * (3/2:ℝ)^l * (B*A) := by
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right (envelope_sum (by decide : 3 ≤ 3) l) hn
    _ ≤ _ := by
      have hb : B ≤ 193 * M / (4:ℝ)^width l := by
        unfold B
        have hu : (4:ℝ)^width l ≤ M := by exact_mod_cast (width_le l).trans hm
        rw [div_add_one (by positivity), div_le_div_iff_of_pos_right (by positivity)]
        linarith
      refine le_trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (rate l) (by positivity))
        (mul_le_mul_of_nonneg_right hb (by unfold A; positivity)) hn (by positivity)) ?_
      unfold A sampleConstant
      rw [show (4:ℝ)^width l = 2^width l * 2^width l by rw [← mul_pow]; norm_num]
      exact le_of_eq (by field_simp; ring)

/-!
## The final positions of a matched block

Use the deepest cut that the sampling estimate permits, or all
remaining digits if fewer than that many are left.
-/

def depth (M : ℕ) : ℕ := ⌊(10/9:ℝ)^Nat.log 3 M⌋₊

theorem depth_pos (M : ℕ) : 1 ≤ depth M :=
  Nat.le_floor (by push_cast; exact one_le_pow₀ (by norm_num))

theorem depth_mono : Monotone depth := fun _ _ h =>
  Nat.floor_mono (pow_le_pow_right₀ (by norm_num) (Nat.log_mono_right h))

theorem depth_le {M : ℕ} (h : 0 < M) : depth M ≤ M := by
  have he : (10/9:ℝ)^Nat.log 3 M ≤ M :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (10/9:ℝ) ≤ 3) _).trans
      (by exact_mod_cast Nat.pow_log_le_self 3 h.ne')
  exact_mod_cast (Nat.floor_le (by positivity)).trans he

private theorem geom_budget (M : ℕ) :
    ∑ d ∈ range (depth M), (9/10:ℝ)^(min (Nat.log 3 M) (d+1)) ≤ 11 := by
  let h := Nat.log 3 M
  calc
    _ ≤ ∑ d ∈ range (depth M), ((9/10:ℝ)^h + (9/10:ℝ)^d) := by
      apply sum_le_sum
      intro d _
      change (9/10:ℝ)^min h (d+1) ≤ _
      rcases le_total h (d+1) with h₁ | h₁
      · rw [min_eq_left h₁]; exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h₁, pow_succ]
        nlinarith [show 0 ≤ (9/10:ℝ)^d by positivity, show 0 ≤ (9/10:ℝ)^h by positivity]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have hu : (depth M:ℝ) * (9/10:ℝ)^h ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity :
          0 ≤ (10/9:ℝ)^h)) (by positivity)).trans ?_
        rw [← mul_pow]
        norm_num
      linarith [geom_sum_mul (9/10:ℝ) (depth M),
        show 0 ≤ (9/10:ℝ)^depth M by positivity]

def lastCost (M m : ℕ) :=
  ∑ d ∈ range (depth M), charge (m-(d+1)) (min (Nat.log 3 M) (d+1))

theorem last_cost_mean {M : ℕ} (hm : 3 ≤ M) (hs : Spaced M) :
    ∑ i ∈ range M, lastCost M (M+i) ≤ M * (11 * sampleConstant) := by
  unfold lastCost
  rw [sum_comm]
  have hh : 1 ≤ Nat.log 3 M := Nat.le_log_of_pow_le (by decide) (by simpa)
  have hn := depth_le (by omega : 0 < M)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (geom_budget M)
    (by unfold sampleConstant; positivity : 0 ≤ sampleConstant * M)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have he := mem_range.mp hd
  simp_rw [show ∀ i, M+i-(d+1) = M-(d+1)+i from fun _ => by omega]
  exact charge_sum hs (by omega)
    ((Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
      (Nat.pow_log_le_self _ (by omega))) _

theorem good_terminal {M : ℕ} (hm : 3 ≤ M) (hs : Spaced M) :
    ∃ m ∈ Ico M (2*M), lastCost M m ≤ 11 * sampleConstant := by
  have hv : ∑ i ∈ range M, lastCost M (M+i) ≤ ∑ _i ∈ range M, 11 * sampleConstant := by
    simpa using last_cost_mean hm hs
  obtain ⟨i,hi,he⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) hv
  exact ⟨M+i, mem_Ico.mpr (by have := mem_range.mp hi; omega), he⟩

/-!
## Positions before the final window

There is one charge per starting position. On the last positions
use the terminal estimate. For the others any depth up to depth M
fits, simultaneously for all the candidate endpoints.
-/

theorem total_of_charges {M : ℕ} (hm : 3 ≤ M) (hs : Spaced M)
    (l : ℕ → ℕ) (hl : ∀ s < 2*M, 1 ≤ l s ∧ l s ≤ depth M) {B : ℝ}
    (hb : ∑ s ∈ range (2*M), charge s (l s) ≤ B) :
    ∃ m ∈ Ico M (2*M), total m (width m) ≤ exp (4 * (11 * sampleConstant + B)) := by
  obtain ⟨m, hmem, hc⟩ := good_terminal hm hs
  obtain ⟨hm₁,hm₂⟩ := mem_Ico.mp hmem
  have hd := (depth_le (by omega : 0 < M)).trans hm₁
  let f (d : ℕ) := if d < depth M then min (Nat.log 3 M) (d+1) else l (m-(d+1))
  have hf (d : ℕ) (hd' : d < m) : 1 ≤ f d ∧ f d ≤ d+1 := by
    have hh : 1 ≤ Nat.log 3 M := Nat.le_log_of_pow_le (by decide) (by simpa)
    have := hl (m-(d+1)) (by omega)
    unfold f
    split <;> omega
  have hv := volume_bound (le_refl m) f hf
  rw [Nat.sub_self, volume_zero_start] at hv
  refine ⟨m,hmem,hv.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num)))⟩
  rw [← sum_range_add_sum_Ico _ hd]
  refine add_le_add (le_trans (le_of_eq ?_) hc) (le_trans ?_ hb)
  · exact sum_congr rfl fun d h => by rw [show f d = _ from ite_eq_left (mem_range.mp h)]
  · apply sum_le_sum_of_injOn (fun d => m-(d+1))
    · intro a ha b hb' hab
      have := (mem_Ico.mp ha).2
      have := (mem_Ico.mp hb').2
      dsimp at hab
      omega
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (by omega)
    · intro d hd'
      simp [f, not_lt.mpr (mem_Ico.mp hd').1]
    · exact fun _ _ _ => charge_nonneg ..

/-- Summable costs before the terminal positions give a uniform bound
on the entire grid along one unbounded sequence. -/
theorem total_of_summable
    (h : Summable fun s => charge s (depth (s/2+1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ m ≥ L, total m (width m) ≤ C := by
  let B := ∑' s, charge s (depth (s/2+1))
  refine ⟨Real.exp (4 * (11 * sampleConstant + B)), Real.exp_pos _, fun L => ?_⟩
  obtain ⟨M,hM,hs⟩ := spaced_scales (L+2)
  have hb : ∑ s ∈ Finset.range (2*M), charge s (depth (s/2+1)) ≤ B :=
    h.sum_le_tsum _ fun _ _ => charge_nonneg ..
  obtain ⟨m,hm,he⟩ := total_of_charges (by omega) hs (fun s => depth (s/2+1))
    (fun s hlt => ⟨depth_pos _, depth_mono (by omega)⟩) hb
  exact ⟨m, by have := (Finset.mem_Ico.mp hm).1; omega, he⟩

end Erdos125
