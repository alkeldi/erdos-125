module

public import Solution.Records
import Mathlib.Analysis.PSeries

/-! # Comparing starts in translated intervals -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Comparing two starts in a translated interval

Dividing the two approximations cancels the initial slope. The height
of the remaining powers is controlled by the distance between starts.
-/

private theorem quotient_error {X Y : ℝ} {l n : ℕ} (hl : 3 ≤ l) (hn : 2*l+1 < n)
    (hx : |X-1| * 3^(n-l) ≤ 4) (hy : |Y-1| * 3^(n-l) ≤ 4) :
    |Y/X - 1| * 3^(n-(2*l+1)) ≤ 4 := by
  have ht : 9 * (3:ℝ)^(n-(2*l+1)) ≤ 3^(n-l) := by
    rw [show (9:ℝ) = 3^2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : 1/2 ≤ X := by
    have h : (9:ℝ) ≤ 3^(n-l) := by
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := n-(2*l+1))]
    have hb : |X-1| ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (X-1))]
    linarith [(abs_le.mp hb).1]
  have hx' : 0 < X := by linarith
  rw [div_sub_one hx'.ne', abs_div, abs_of_pos hx', div_mul_eq_mul_div, div_le_iff₀ hx']
  have hh := mul_le_mul_of_nonneg_right (abs_sub_le Y 1 X) (by positivity : 0 ≤ (3:ℝ)^(n-l))
  rw [abs_sub_comm 1 X] at hh
  linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (Y-X))]

private theorem pair_gap {s d l n a b : ℕ} (hl : 3 ≤ l) (hn : l ≤ n) (hd : n ≤ d)
    (ha : a ∈ nodes n) (hb : b ∈ nodes n)
    (ha' : Aligned s l n a) (hb' : Aligned (s+d) l n b) :
    (n:ℝ)+1 ≤ 2 * gapFactor d * (l+1) := by
  by_cases h : n ≤ 2*l+1
  · have ht : (n:ℝ) ≤ 2*l+1 := by exact_mod_cast h
    nlinarith [gapFactor_ge (show 0 < d by omega), Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨u,v,hu,hv,h₁,h₂,hx⟩ := aligned_ratio hl hn ha ha'
  obtain ⟨w,z,hw,hz,h₃,h₄,hy⟩ := aligned_ratio hl hn hb hb'
  have he := quotient_error hl (by omega : 2*l+1 < n) hx hy
  have hr : 0 < ratio (s+l) := by linarith [(ratio_bounds (s+l)).1]
  have eq : ratio (s+d+l) * (w/(z:ℝ)) / (ratio (s+l) * (u/(v:ℝ))) =
      4^span (s+l) d / 3^d * ((↑(w*v:ℕ):ℝ)/↑(u*z:ℕ)) := by
    rw [show s+d+l = s+l+d by omega, ← ratio_shift]
    push_cast
    field_simp
  rw [eq] at he
  have hp : span (s+l) d ≤ d := by
    simpa [span] using width_sub (Nat.le_add_right (s+l) d)
  have hprod {a b : ℕ} (h₁ : a ≤ 3^l) (h₂ : b ≤ 3^(l+1)) : a*b ≤ 3^(2*l+1) := by
    simpa only [← pow_add, show l+(l+1) = 2*l+1 by omega] using Nat.mul_le_mul h₁ h₂
  have h₅ := hprod h₃ h₂
  have h₆ := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ (2*l+1))
  have hg := approximation_gap (s := d) (by omega : 2*l+1 ≤ n) hp (by omega) (by omega)
    (Nat.mul_pos hw hv) (Nat.mul_pos hu hz) (h₅.trans h₆) ((hprod h₁ h₄).trans h₆)
    (h₅.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) he
  push_cast at hg
  linarith

/-- Up to their separation, two starts cannot both have few corrections.
This is uniform in the translation s, even when s is much larger than d. -/
theorem pair_length (s : ℕ) {n d : ℕ} (hd : 0 < d) (hn : n ≤ d) :
    (n:ℝ)+2 ≤ 4 * (2 * gapFactor d + 1)^(defect s n + defect (s+d) n + 1) := by
  obtain ⟨x,hx,ex⟩ := realizes s n
  obtain ⟨y,hy,ey⟩ := realizes (s+d) n
  rw [← ex, ← ey]
  refine length_of_gaps ((activity_mono s x).add (activity_mono (s+d) y))
    (by linarith [gapFactor_ge hd]) ?_ n hn
  intro l m hl hm hmd he
  change activity s m x + activity (s+d) m y = activity s l x + activity (s+d) l y at he
  have h₁ : activity s l x ≤ activity s m x := activity_mono _ _ hm
  have h₂ : activity (s+d) l y ≤ activity (s+d) m y := activity_mono _ _ hm
  obtain ⟨a,ha,ax,bx⟩ := node_at (by omega : 1 ≤ m) hx
  obtain ⟨b,hb,ay,by'⟩ := node_at (by omega : 1 ≤ m) hy
  exact pair_gap (s := s) hl hm hmd ha hb (aligned_of_quiet hm ax bx (by omega))
    (aligned_of_quiet hm ay by' (by omega))

/-! ## Counting in translated intervals of starts

Apply the count only at the diameter of the set in question. The
two extreme starts put the price above the logarithmic threshold.
-/

def testDepth (d : ℕ) := ⌊(d:ℝ)^(1/200:ℝ)⌋₊

/-- The remaining arithmetic estimate at a single positive depth exponent. -/
def WindowCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ s r : ℕ,
    log d ≤ 1600*r*log (log d) →
    (((Icc s (s+d)).filter fun i => defect i (testDepth d) ≤ r).card : ℝ) ≤ exp (ε*r)

private theorem depth_fits {d n : ℕ} (hd : 1000 ≤ log d)
    (hn : log d ≤ 100 * (1 + log ((n:ℝ)+2))) : testDepth d ≤ n := by
  have hp : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg d), log_zero] at hd
    norm_num at hd
  have hu := log_le_log (by positivity : (0:ℝ) < n+2)
    (show (n:ℝ)+2 ≤ 2*(n+1) by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [log_mul (by norm_num) (by positivity)] at hu
  apply Nat.lt_succ_iff.mp
  apply Nat.floor_lt (by positivity) |>.mpr
  rw [← log_lt_log_iff (by positivity) (by positivity), log_rpow hp, Nat.cast_succ]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem pair_threshold :
    ∀ᶠ d : ℕ in atTop, ∀ s r : ℕ,
      defect s (testDepth d) ≤ r → defect (s+d) (testDepth d) ≤ r →
      log d ≤ 1600*r*log (log d) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (4000^2)),
    ht.eventually (eventually_ge_atTop (100 + 32*logFactor))] with d hd hlarge hC
  change (4000:ℝ)^2 ≤ log d at hlarge
  change 100 + 32*logFactor ≤ log d at hC
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hl : 1 ≤ log d := by linarith
  have hl' : 0 < log d := by linarith
  have hc : 2 * gapFactor d + 1 ≤ log d ^ 2 := by
    unfold gapFactor
    rw [log_mul (by norm_num) hp.ne']
    nlinarith [logFactor_pos, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_right hC hl'.le,
      mul_le_mul_of_nonneg_left hl logFactor_pos.le,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) logFactor_pos.le]
  have hsmall : 2000 * log (log d) ≤ log d := by
    have hm := log_le_rpow_div hl'.le (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at hm
    have hs : 4000 ≤ √(log d) := (Real.le_sqrt (by norm_num) hl'.le).mpr hlarge
    nlinarith [Real.sq_sqrt hl'.le]
  have hn : testDepth d ≤ d := Nat.floor_le_of_le
    ((rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/200 ≤ 1)).trans_eq (rpow_one _))
  intro s r hx hy
  have h : (d:ℝ)^(1/200:ℝ) ≤ 4 * (log d ^ 2)^(r+r+1) := by
    refine le_trans (b := (testDepth d:ℝ)+2) ?_ ((pair_length s hd hn).trans ?_)
    · unfold testDepth; linarith [Nat.lt_floor_add_one ((d:ℝ)^(1/200:ℝ))]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by linarith [gapFactor_ge hd]) hc _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hl) (by omega))) (by norm_num)
  have hh := log_le_log (by positivity) h
  rw [log_rpow hp, log_mul (by norm_num) (by positivity), log_pow, log_pow] at hh
  push_cast at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

/-- Each point can be tested at a different depth, provided it is long
enough for the diameter. This covers both dyadic starts and scan gaps. -/
theorem WindowCount.bound (hw : WindowCount) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : Finset ℕ, ∀ r : ℕ,
      (∀ s ∈ S, ∀ d : ℕ, 0 < d → s+d ∈ S → ∀ i ∈ S,
        ∃ n : ℕ, log d ≤ 100 * (1 + log ((n:ℝ)+2)) ∧ defect i n ≤ r) →
      (S.card:ℝ) ≤ C * exp (ε*r) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((hw _ he).and
    (pair_threshold.and ((eventually_gt_atTop 0).and (ht.eventually (eventually_ge_atTop 1000)))))
  refine ⟨D+1, by simp, fun S r h => ?_⟩
  rcases S.eq_empty_or_nonempty with h₀ | h₀
  · rw [h₀,card_empty,Nat.cast_zero]; positivity
  let s := S.min' h₀
  let d := S.max' h₀ - s
  have hs : s ∈ S := min'_mem _ _
  have hd : s+d = S.max' h₀ := Nat.add_sub_of_le (le_max' _ _ hs)
  have htop : s+d ∈ S := hd.symm ▸ max'_mem S h₀
  have hsub : S ⊆ Icc s (s+d) :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, (le_max' _ _ hi).trans_eq hd.symm⟩
  by_cases hbig : D ≤ d
  · obtain ⟨hcount,hpair,hpos,hl⟩ := hD d hbig
    have hm (i) (hi : i ∈ S) : defect i (testDepth d) ≤ r := by
      obtain ⟨n,hn,hc⟩ := h s hs d hpos htop i hi
      exact (defect_mono i (depth_fits hl hn)).trans hc
    refine le_trans ?_ ((hcount s r (hpair s r (hm _ hs) (hm _ htop))).trans
      (le_mul_of_one_le_left (exp_pos _).le (by simp)))
    exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨hsub hi,hm _ hi⟩)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  have hu := card_le_card hsub
  rw [Nat.card_Icc] at hu
  exact_mod_cast (show S.card ≤ D+1 by omega)

/-! ## Weights of possible restart positions in a backward scan -/

/-- Summing the penalties loses half of the exponent to the count. -/
theorem penalty_bound {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (S : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ r : ℕ, ((S.filter fun i => f i = r).card : ℝ) ≤ C * exp (δ/2*r)) :
    ∑ i ∈ S, exp (-(δ*f i)) ≤ ∑' r : ℕ, C * exp (-δ/2)^r := by
  have hg := (summable_geometric_of_lt_one (exp_pos (-δ/2)).le
    (exp_lt_one_iff.mpr (by linarith))).mul_left C
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi : ∀ i ∈ S, f i ∈ S.image f)]
  refine le_trans ?_ (hg.sum_le_tsum (S.image f) fun _ _ => by positivity)
  apply sum_le_sum
  intro r _
  calc
    _ = ∑ i ∈ S with f i = r, exp (-(δ*r)) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ C * exp (δ/2*r) * exp (-(δ*r)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h r) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, ← exp_natCast_mul]; congr 2; ring

/-- Among gaps ending at n, group the lengths by powers of two.
In each group every gap is at least the diameter of the starts. -/
theorem WindowCount.endpoints (hw : WindowCount) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      ∑ t ∈ range n, exp (-(δ*defect t (n-t))) / ((Nat.log 2 (n-t):ℝ)+1)^2 ≤ A := by
  obtain ⟨C,hC,h⟩ := hw.bound (half_pos hd)
  let G := ∑' r : ℕ, C * exp (-δ/2)^r
  have hc : 0 ≤ C := by linarith
  have hg : 0 ≤ G := tsum_nonneg fun _ => by positivity
  have hs : Summable fun j : ℕ => G / ((j:ℝ)+1)^2 := by
    simpa [div_eq_mul_inv] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))).mul_left G
  refine ⟨∑' j : ℕ, G / ((j:ℝ)+1)^2,tsum_nonneg (fun _ => by positivity),fun n => ?_⟩
  let b (t : ℕ) := Nat.log 2 (n-t)
  let f (t : ℕ) := defect t (n-t)
  have hb (t) (ht : t ∈ range n) : 2^b t ≤ n-t ∧ n-t < 2^b t * 2 :=
    ⟨Nat.pow_log_le_self _ (by have := mem_range.mp ht; omega),
      by simpa [b,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n-t)⟩
  rw [← sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem b ht :
    ∀ t ∈ range n, b t ∈ (range n).image b)]
  refine le_trans ?_ (hs.sum_le_tsum ((range n).image b) fun _ _ => by positivity)
  apply sum_le_sum
  intro j _
  let S := (range n).filter fun t => b t = j
  have fit (i) (hi : i ∈ S) : 2^j ≤ n-i ∧ n-i < 2^j * 2 := by
    rw [← (mem_filter.mp hi).2]
    exact hb _ (mem_filter.mp hi).1
  calc
    _ = ∑ t ∈ S, exp (-(δ*f t)) / ((j:ℝ)+1)^2 := by
      refine sum_congr rfl fun t ht => ?_
      rw [← (mem_filter.mp ht).2]
    _ ≤ _ := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply penalty_bound hd hc S f
      intro r
      apply h
      intro s hs d hd ht i hi
      have h₁ := fit _ (mem_filter.mp hs).1
      have h₂ := fit _ (mem_filter.mp ht).1
      have h₃ := fit _ (mem_filter.mp hi).1
      have h₄ := mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1
      have hl := log_le_log (by positivity : (0:ℝ) < d)
        (by exact_mod_cast (show d ≤ n-i+2 by omega) : (d:ℝ) ≤ ↑(n-i:ℕ)+2)
      exact ⟨n-i,by linarith [log_natCast_nonneg d],(mem_filter.mp hi).2.le⟩

end Erdos125
