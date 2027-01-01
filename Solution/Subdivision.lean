module

public import Solution.Fourier
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Subdivision of the Fourier grid -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real

/-!
## Translation of a finite Fourier sum

The triangular sum over differences is largest at the origin. A
translated interval fits under two translates of the triangle.
-/

def triangle (h : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  ∑ i ∈ range h, ∑ j ∈ range h, f (z + (j-i : ℝ))

def Peaks (h : ℕ) (f : ℝ → ℝ) :=
  ∀ z u : ℝ, triangle h (fun x => f x * cos (u*x)) z ≤
    triangle h (fun x => f x * cos (u*x)) 0

theorem peaks_one (h : ℕ) : Peaks h (fun _ => 1) := by
  intro z u
  let c := ∑ i ∈ range h, cos (u*i)
  let s := ∑ i ∈ range h, sin (u*i)
  have form (t : ℝ) :
      triangle h (fun x => 1 * cos (u*x)) t = cos (u*t) * (c^2+s^2) := by
    simp only [triangle, one_mul, mul_add, mul_sub, cos_add, cos_sub, sin_sub, sum_sub_distrib,
      sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    unfold c s
    ring
  rw [form, form, mul_zero, cos_zero, one_mul]
  exact mul_le_of_le_one_left (by positivity) (cos_le_one _)

theorem Peaks.step {h : ℕ} {f : ℝ → ℝ} (hf : Peaks h f) (v : ℝ) :
    Peaks h (fun x => f x * weight (x*v)) := by
  intro z u
  let w := 2*π*v
  have eq (x : ℝ) : f x * weight (x*v) * cos (u*x) =
      (2 * (f x * cos (u*x)) + f x * cos ((u+w)*x) + f x * cos ((u-w)*x))/4 := by
    rw [add_mul u, sub_mul u, cos_add, cos_sub, weight,
      show w*x = 2*(π*(x*v)) by unfold w; ring, cos_two_mul]
    ring
  unfold triangle
  simp only [eq, ← sum_div, sum_add_distrib, ← Finset.mul_sum]
  have h₁ := hf z u
  have h₂ := hf z (u+w)
  have h₃ := hf z (u-w)
  unfold triangle at h₁ h₂ h₃
  linarith

private theorem Peaks.extend {h : ℕ} {f : ℝ → ℝ} (hf : Peaks h f) (b k : ℕ) (c : ℝ) :
    Peaks h (fun x => f x * product b k (x*c)) := by
  induction k with
  | zero => simpa [product] using hf
  | succ k ih =>
    simp only [product, prod_range_succ, ← mul_assoc]
    simpa only [product, ← mul_assoc] using ih.step (c*(b:ℝ)^k)

private theorem center_le {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f (-x) = f x)
    (h : ℕ) : triangle h f 0 ≤ h * (2 * ∑ t ∈ range h, f t) := by
  let g (i j : ℕ) := if j ≤ i then f ((i:ℝ)-j) else 0
  have bound (i : ℕ) (hi : i ∈ range h) : ∑ j ∈ range h, g i j ≤ ∑ t ∈ range h, f t := by
    unfold g
    rw [← sum_filter]
    apply sum_le_sum_of_injOn (fun j => i-j)
    · intro a ha b hb hab
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      dsimp at hab
      omega
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr
        (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hi))
    · intro j hj
      rw [Nat.cast_sub (mem_filter.mp hj).2]
    · exact fun _ _ _ => hf _
  have hu := sum_le_sum bound
  rw [sum_const, card_range, nsmul_eq_mul] at hu
  calc
    _ ≤ ∑ i ∈ range h, ∑ j ∈ range h, (g i j + g j i) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [zero_add]
      unfold g
      have e : f ((i:ℝ)-j) = f ((j:ℝ)-i) := by rw [← neg_sub, he]
      split_ifs <;> first | omega | linarith [hf ((j:ℝ)-i)]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => g j i)]
      linarith

private theorem cover {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (z : ℝ) (h : ℕ) :
    h * (∑ j ∈ range h, f (z+j)) ≤ triangle h f z + triangle h f (z+h) := by
  rw [← nsmul_eq_mul, ← card_range h, ← sum_const, card_range, triangle, triangle,
    ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  let g (j : ℕ) := f (z + (j-i : ℝ))
  have e : ∑ j ∈ range (h+h), g j =
      ∑ j ∈ range h, f (z + (j-i : ℝ)) + ∑ j ∈ range h, f (z+h+(j-i : ℝ)) := by
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold g
    push_cast
    congr 1
    ring
  rw [← e]
  apply sum_le_sum_of_injOn (fun j => i+j)
  · exact (add_right_injective i).injOn
  · exact image_subset_iff.mpr fun j hj => mem_range.mpr
      (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj))
  · intro j _
    simp [g]
  · exact fun _ _ _ => hf _

theorem Peaks.translate {h : ℕ} {f : ℝ → ℝ} (hp : Peaks h f)
    (hn : ∀ x, 0 ≤ f x) (he : ∀ x, f (-x) = f x) (z : ℝ) :
    ∑ t ∈ range h, f (z+t) ≤ 4 * ∑ t ∈ range h, f t := by
  by_cases hh : h = 0
  · simp [hh]
  have hc (y : ℝ) : triangle h f y ≤ h * (2 * ∑ t ∈ range h, f t) := by
    refine le_trans ?_ (center_le hn he h)
    simpa using hp y 0
  change ∑ t ∈ range h, f (z+t) ≤ 4 * ∑ t ∈ range h, f t
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (h:ℝ))
  linarith [cover hn z h, hc z, hc (z+h)]

/-- A translated sum of a product of the two masks is at most four
times the sum on the same number of consecutive points starting at 0. -/
theorem translate_le (k l h : ℕ) (a b z : ℝ) :
    ∑ t ∈ range h, product 3 k ((z+t)*a) * product 4 l ((z+t)*b) ≤
      4 * ∑ t ∈ range h, product 3 k (t*a) * product 4 l (t*b) := by
  let f (x : ℝ) := product 3 k (x*a) * product 4 l (x*b)
  have hn (x : ℝ) : 0 ≤ f x := mul_nonneg (product_nonneg ..) (product_nonneg ..)
  have he (x : ℝ) : f (-x) = f x := by simp [f, product, weight]
  have hp : Peaks h f := by
    simpa only [one_mul] using ((peaks_one h).extend 3 k a).extend 4 l b
  exact hp.translate hn he z

/-!
## Spacing of matched scales

A new record for the distance of d·log₄(3) to an integer separates
all earlier multiples. The two integer approximations have a nonzero
determinant. We only need arbitrarily large record lengths.
-/

def angle := log 3 / log 4
def error (d : ℕ) := |d * angle - round (d * angle)|

private theorem error_pos {d : ℕ} (hd : 0 < d) : 0 < error d := by
  rw [error, abs_pos, sub_ne_zero]
  intro he
  have h₄ := log_pos (show (1:ℝ) < 4 by norm_num)
  have h₃ := log_pos (show (1:ℝ) < 3 by norm_num)
  have hp : 0 < (round (d * angle) : ℝ) := by
    rw [← he]
    unfold angle
    positivity
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le (Int.cast_pos.mp hp).le
  rw [hn, Int.cast_natCast, angle, ← mul_div_assoc, div_eq_iff h₄.ne',
    ← log_pow, ← log_pow] at he
  have h : 3^d = 4^n := by
    have heq : (3:ℝ)^d = 4^n := log_injOn_pos (by simp) (by simp) he
    exact_mod_cast heq
  exact (by decide : ¬3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow
    (h ▸ dvd_pow_self 3 hd.ne' : 3 ∣ 4^n))

private theorem determinant {d M : ℕ} (hd : 0 < d) (hlt : d < M)
    (hr : error M < error d) : 1 ≤ 2 * (M:ℝ) * error d := by
  let u := round (d * angle)
  let v := round (M * angle)
  let z : ℤ := M*u - d*v
  have he : (z:ℝ) = d*(M*angle-v) - M*(d*angle-u) := by
    unfold z
    push_cast
    ring
  have h₁ : (d:ℝ) * error M < M * error d :=
    (mul_lt_mul_of_pos_left hr (by positivity : (0:ℝ) < d)).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (error_pos hd).le)
  have h₂ : |(d:ℝ)*(M*angle-v)| < |(M:ℝ)*(d*angle-u)| := by
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact h₁
  have hn : z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, eq_comm, sub_eq_zero] at he
    exact h₂.ne (congrArg abs he)
  have hz : 1 ≤ |(z:ℝ)| := by
    have hi : (1:ℤ) ≤ |z| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast hi
  rw [he] at hz
  have hb := hz.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at hb
  change 1 ≤ (d:ℝ)*error M + M*error d at hb
  linarith

private theorem separated_multiples (L : ℕ) :
    ∃ M ≥ L+1, ∀ d : ℕ, 0 < d → d < M → 1 ≤ 2 * (M:ℝ) * error d := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image (Icc 1 (L+1)) error
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hk' := error_pos (mem_Icc.mp hk).1
  by_cases h : ∃ d : ℕ, 0 < d ∧ error d < error k
  · obtain ⟨hpos, hsmall⟩ := Nat.find_spec h
    have hbig : L+1 ≤ Nat.find h := by
      by_contra! he
      exact hsmall.not_ge (hmin _ (mem_Icc.mpr ⟨hpos, he.le⟩))
    refine ⟨_, hbig, fun d hd hlt => determinant hd hlt (hsmall.trans_le ?_)⟩
    exact le_of_not_gt fun he => Nat.find_min h hlt ⟨hd, he⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt (1 / error k)
    refine ⟨max (L+1) n, le_max_left _ _, fun d hd _ => ?_⟩
    have he : error k ≤ error d := le_of_not_gt fun he => h ⟨d, hd, he⟩
    refine ((div_lt_iff₀ hk').mp hn).le.trans <|
      mul_le_mul ?_ he hk'.le (by positivity)
    have : (n:ℝ) ≤ ↑(max (L+1) n) := by exact_mod_cast le_max_right (L+1) n
    linarith

def ratio (m : ℕ) : ℝ := 4^width m / 3^m

theorem ratio_bounds (m : ℕ) : 1/4 < ratio m ∧ ratio m ≤ 1 := by
  unfold ratio
  rw [div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, div_le_iff₀ (by positivity),
    one_mul]
  constructor
  · have h := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (3^m)
    rw [pow_succ] at h
    exact_mod_cast h
  · exact_mod_cast width_le m

private theorem log_ratio (m : ℕ) :
    log (ratio m) = width m * log 4 - m * log 3 := by
  rw [ratio, log_div (by positivity) (by positivity), log_pow, log_pow]

theorem log_diff {x y : ℝ} (hx : 1/4 < x) (hy : 1/4 < y) :
    |log x - log y| ≤ 4*|x-y| := by
  have aux {a b : ℝ} (ha : 1/4 < a) (hb : 1/4 < b) :
      log a - log b ≤ 4*|a-b| := by
    have hap : 0 < a := by linarith
    have hbp : 0 < b := by linarith
    rw [← log_div hap.ne' hbp.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hbp]
    nlinarith [le_abs_self (a-b), mul_nonneg (abs_nonneg (a-b)) (sub_nonneg.mpr hb.le)]
  rw [abs_sub_le_iff]
  exact ⟨aux hx hy, by rw [abs_sub_comm]; exact aux hy hx⟩

private theorem error_le {i j : ℕ} (h : i < j) :
    error (j-i) ≤ 8 * |ratio i - ratio j| := by
  have h₄ : 1/2 ≤ log 4 := by
    have hlog := log_le_sub_one_of_pos (show (0:ℝ) < 4⁻¹ by norm_num)
    rw [log_inv] at hlog
    linarith
  have hp : 0 < log 4 := by linarith
  have e : ((j-i:ℕ):ℝ) * angle - ((↑(width j) - ↑(width i) : ℤ) : ℝ) =
      (log (ratio i) - log (ratio j)) / log 4 := by
    rw [log_ratio, log_ratio, angle, Nat.cast_sub h.le]
    push_cast
    field_simp
    ring
  unfold error
  refine (round_le _ ((width j:ℤ) - width i)).trans ?_
  rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hu := log_diff (ratio_bounds i).1 (ratio_bounds j).1
  nlinarith [mul_le_mul_of_nonneg_left h₄ (abs_nonneg (ratio i - ratio j))]

def Spaced (M : ℕ) : Prop :=
  ∀ S : ℕ, ∀ i ∈ range M, ∀ j ∈ range M, i ≠ j →
    1 ≤ 16 * (M:ℝ) * |ratio (S+i) - ratio (S+j)|

private theorem spaced_of_record {M : ℕ}
    (sep : ∀ d : ℕ, 0 < d → d < M → 1 ≤ 2 * (M:ℝ) * error d) :
    Spaced M := by
  intro S
  have aux (i j : ℕ) (hij : i < j) (hj : j ∈ range M) :
      1 ≤ 16 * (M:ℝ) * |ratio (S+i) - ratio (S+j)| := by
    have h := sep (S+j-(S+i)) (by omega) (by have := mem_range.mp hj; omega)
    refine (h.trans (mul_le_mul_of_nonneg_left (error_le (by omega)) (by positivity))).trans_eq ?_
    ring
  intro i hi j hj hne
  rcases hne.lt_or_gt with h | h
  · exact aux i j h hj
  · rw [abs_sub_comm]
    exact aux j i h hi

/-- There are arbitrarily long intervals on which the scale ratios are
separated by a constant times the reciprocal of the interval length. -/
theorem spaced_scales (L : ℕ) : ∃ M ≥ L+1, Spaced M := by
  obtain ⟨M,hM,sep⟩ := separated_multiples L
  refine ⟨M,hM,?_⟩
  exact spaced_of_record sep

/-- A separated block fitting inside a given length. -/
theorem spaced_below {N : ℕ} (hn : 0 < N) :
    ∃ M : ℕ, 0 < M ∧ M ≤ N ∧ Spaced M ∧ error M ≤ 1 / (N+1) := by
  obtain ⟨q,hq,hqn,he⟩ := exists_nat_abs_mul_sub_round_le angle hn
  have hex : ∃ m, 0 < m ∧ error m ≤ 1 / (N+1) := ⟨q,hq,he⟩
  obtain ⟨hm,hu⟩ := Nat.find_spec hex
  refine ⟨_,hm,(Nat.find_min' hex ⟨hq,he⟩).trans hqn,spaced_of_record ?_,hu⟩
  intro d hd hd'
  exact determinant hd hd' (hu.trans_lt (lt_of_not_ge fun h => Nat.find_min hex hd' ⟨hd,h⟩))

/-!
## Splitting a finite block at a chosen depth

A window starts after s ternary digits and contains d more. The base-four
digits consumed over that same interval telescope when the window splits.
-/

def span (s d : ℕ) := width (s+d) - width s

def window (s d : ℕ) (x : ℝ) :=
  product 3 d (x / 3^d) * product 4 (span s d) (ratio s * x / 3^d)

def volume (s d : ℕ) := ∑ t ∈ range (3^d), window s d t

theorem volume_zero_start (m : ℕ) : volume 0 m = total m (width m) := by
  have h : width 0 = 0 := by decide
  simp [volume, window, span, ratio, h, total, mass]

theorem volume_zero_length (s : ℕ) : volume s 0 = 1 := by
  simp [volume, window, product, span]

theorem window_nonneg (s d : ℕ) (x : ℝ) : 0 ≤ window s d x :=
  mul_nonneg (product_nonneg ..) (product_nonneg ..)

theorem window_le_one (s d : ℕ) (x : ℝ) : window s d x ≤ 1 :=
  (mul_le_of_le_one_left (product_nonneg ..) (product_le_one ..)).trans (product_le_one ..)

private theorem width_mono : Monotone width :=
  fun _ _ h => Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h)

theorem span_ge (s d : ℕ) : width d ≤ span s d := by
  have hs : width s + width d ≤ width (s+d) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 4)
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (width_le _) (width_le _)
  unfold span
  omega

theorem ratio_shift (s d : ℕ) : ratio s * 4^span s d / 3^d = ratio (s+d) := by
  have he : (4:ℝ)^width s * 4^span s d = 4^width (s+d) := by
    rw [← pow_add, span, Nat.add_sub_of_le (width_mono (Nat.le_add_right ..))]
  unfold ratio
  rw [← he, pow_add]
  ring

def paired (f : ℕ → ℕ → ℝ → ℝ) (s d : ℕ) (x : ℝ) :=
  f 3 d (x / 3^d) * f 4 (span s d) (ratio s * x / 3^d)

theorem paired_split {f : ℕ → ℕ → ℝ → ℝ}
    (hf : ∀ b n k x, f b (n+k) x = f b n x * f b k (x*(b:ℝ)^n)) (s l h : ℕ) (x : ℝ) :
    paired f s (l+h) x = paired f s l (x / 3^h) * paired f (s+l) h x := by
  have he : span s (l+h) = span s l + span (s+l) h := by
    have := width_mono (Nat.le_add_right s l)
    have := width_mono (Nat.le_add_right (s+l) h)
    unfold span
    rw [← Nat.add_assoc]
    omega
  unfold paired
  rw [he, hf, hf 4, ← ratio_shift]
  push_cast
  rw [pow_add]
  have ht : x / (3^l*3^h) * 3^l = x / 3^h := by field_simp
  have hu : ratio s*x / (3^l*3^h) * 4^span s l = ratio s*4^span s l/3^l*x/3^h := by ring
  rw [ht, hu, show x/3^h/3^l = x/(3^l*3^h) by ring,
    show ratio s*(x/3^h)/3^l = ratio s*x/(3^l*3^h) by ring]
  ring

theorem window_split (s l h : ℕ) (x : ℝ) :
    window s (l+h) x = window s l (x / 3^h) * window (s+l) h x :=
  paired_split product_add s l h x

theorem window_translate (s h : ℕ) (z : ℝ) :
    ∑ t ∈ range (3^h), window s h (z+t) ≤ 4 * volume s h := by
  simpa only [volume, window, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using translate_le h (span s h) (3^h) ((3:ℝ)^h)⁻¹ (ratio s * ((3:ℝ)^h)⁻¹) z

/-!
## A finite recurrence for the two outer cells

Sum the central part directly and cover the remaining points by cells
at a chosen depth. Inside each cell we can stop or refine again.
-/

def cell (s l a : ℕ) :=
  sSup (window s l '' Set.Icc (a:ℝ) (a+1))

def levelCharge (s l : ℕ) :=
  ∑ a ∈ Ico (3^(l-1)) (3^l), cell s l a

theorem cell_nonneg (s l a : ℕ) : 0 ≤ cell s l a := by
  apply Real.sSup_nonneg
  rintro _ ⟨x,_,rfl⟩
  exact window_nonneg ..

private theorem window_le_cell {x : ℝ} {a : ℕ} (hx : x ∈ Set.Icc (a:ℝ) (a+1)) (s l : ℕ) :
    window s l x ≤ cell s l a := by
  refine le_csSup ⟨1, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y,_,rfl⟩
  exact window_le_one ..

theorem sum_blocks (f : ℕ → ℝ) (a b H : ℕ) (hab : a ≤ b) :
    ∑ t ∈ Ico (a*H) (b*H), f t =
      ∑ j ∈ Ico a b, ∑ i ∈ range H, f (j*H+i) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [← sum_Ico_consecutive _ (Nat.mul_le_mul_right _ hb)
      (Nat.mul_le_mul_right _ (Nat.le_succ b)), ih, sum_Ico_succ_top hb, Nat.succ_mul,
      sum_Ico_eq_sum_range f, Nat.add_sub_cancel_left]

/-- The cheapest subdivision of this cell using at most r more digits. -/
def price (s : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, l, a => cell s l a
  | r+1, l, a => min (cell s l a)
      (∑ j ∈ range 3, price s r (l+1) (a*3+j))

def charge (s l : ℕ) := ∑ a ∈ Ico 1 3, price s (l-1) 1 a

theorem price_nonneg (s r k a : ℕ) : 0 ≤ price s r k a := by
  induction r generalizing k a with
  | zero => exact cell_nonneg ..
  | succ r ih =>
    rw [price]
    exact le_min (cell_nonneg ..) (sum_nonneg fun _ _ => ih ..)

theorem price_le_cell (s r k a : ℕ) : price s r k a ≤ cell s k a := by
  cases r with
  | zero => exact le_rfl
  | succ => exact min_le_left _ _

theorem charge_nonneg (s l : ℕ) : 0 ≤ charge s l :=
  sum_nonneg fun _ _ => price_nonneg ..

theorem charge_le_level (s : ℕ) {l : ℕ} (hl : 0 < l) : charge s l ≤ levelCharge s l := by
  have h (r k : ℕ) :
      ∑ a ∈ Ico (3^k) (3^(k+1)), price s r (k+1) a ≤ levelCharge s (k+1+r) := by
    induction r generalizing k with
    | zero => simp [levelCharge, price]
    | succ r ih =>
      have hu := ih (k+1)
      rw [show k+1+(r+1) = k+1+1+r by omega]
      refine le_trans ?_ hu
      rw [pow_succ 3 (k+1), pow_succ 3 k, sum_blocks _ _ _ _ (by
        exact Nat.pow_le_pow_right (by decide) (Nat.le_succ k))]
      exact sum_le_sum fun _ _ => min_le_right _ _
  simpa only [charge, pow_zero, pow_one, zero_add, Nat.add_sub_of_le hl] using h (l-1) 0

private theorem block_le (s l h j : ℕ) :
    ∑ i ∈ range (3^h), window s (l+h) (↑(j*3^h+i : ℕ)) ≤
      cell s l j * (4 * volume (s+l) h) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (window_translate (s+l) h (↑(j*3^h:ℕ)))
    (cell_nonneg s l j))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hl : (i:ℝ) < 3^h := by exact_mod_cast mem_range.mp hi
  have hx : (↑(j*3^h+i:ℕ):ℝ)/3^h ∈ Set.Icc (j:ℝ) (j+1) := by
    push_cast
    rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [window_split]
  rw [← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (window_le_cell hx ..) (window_nonneg ..)

private theorem refined_le {s d : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (later : ∀ k h, 1 ≤ k → k+h = d+1 → volume (s+k) h ≤ B)
    (r k h a : ℕ) (hk : 1 ≤ k) (he : k+h = d+1) (hr : r ≤ h) :
    ∑ i ∈ range (3^h), window s (d+1) (↑(a*3^h+i : ℕ)) ≤
      price s r k a * (4*B) := by
  have stop (k h a : ℕ) (hk : 1 ≤ k) (he : k+h = d+1) : ∑ i ∈ range (3^h), window s (d+1) (↑(a*3^h+i : ℕ)) ≤
      cell s k a * (4*B) := by
    rw [← he]
    exact (block_le s k h a).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (later k h hk he) (by norm_num)) (cell_nonneg ..))
  induction r generalizing k h a with
  | zero => exact stop _ _ _ hk he
  | succ r ih =>
    rw [price, min_mul_of_nonneg _ _ (by positivity)]
    refine le_min (stop _ _ _ hk he) ?_
    obtain _ | h := h
    · omega
    have split (f : ℕ → ℝ) :
        ∑ i ∈ range (3^(h+1)), f i =
          ∑ j ∈ range 3, ∑ u ∈ range (3^h), f (j*3^h+u) := by
      simpa only [Nat.zero_mul, Nat.Ico_zero_eq_range, pow_succ'] using
        sum_blocks f 0 3 (3^h) (by decide)
    rw [split, sum_mul]
    apply sum_le_sum
    intro j _
    have e (u : ℕ) : a*3^(h+1)+(j*3^h+u) = (a*3+j)*3^h+u := by ring
    simp_rw [e]
    exact ih (k+1) h _ (by omega) (by omega) (by omega)

theorem volume_step {s d l : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (later : ∀ k h, 1 ≤ k → k+h = d+1 → volume (s+k) h ≤ B)
    (hl : 1 ≤ l) (hu : l ≤ d+1) :
    volume s (d+1) ≤ B + charge s l * (4*B) := by
  rw [volume, ← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.le_succ d))]
  apply add_le_add
  · refine le_trans ?_ (later 1 d le_rfl (by omega))
    apply sum_le_sum
    intro t _
    rw [Nat.add_comm d, window_split]
    exact mul_le_of_le_one_left (window_nonneg ..) (window_le_one ..)
  · have e (f : ℕ → ℝ) :
        ∑ t ∈ Ico (3^d) (3^(d+1)), f t =
          ∑ a ∈ Ico 1 3, ∑ i ∈ range (3^d), f (a*3^d+i) := by
      simpa only [one_mul, pow_succ'] using sum_blocks f 1 3 (3^d) (by decide)
    rw [e, charge, sum_mul]
    exact sum_le_sum fun a _ => refined_le hb later _ 1 d a le_rfl (by omega) (by omega)

/-- A choice of depth for each remaining length bounds the full sum by
the exponential of the accumulated charges. -/
theorem volume_bound {m n : ℕ} (hnm : n ≤ m) (l : ℕ → ℕ)
    (hl : ∀ d < n, 1 ≤ l d ∧ l d ≤ d+1) :
    volume (m-n) n ≤ exp (4 * ∑ d ∈ range n, charge (m-(d+1)) (l d)) := by
  let c (d : ℕ) := charge (m-(d+1)) (l d)
  have mono : Monotone (fun r : ℕ => exp (4 * ∑ d ∈ range r, c d)) := by
    intro a b hab
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono hab) fun _ _ _ => charge_nonneg ..)
      (by norm_num))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [volume_zero_length]
    | succ d =>
      obtain ⟨ha,hb⟩ := hl d (Nat.lt_succ_self d)
      have later (k h : ℕ) (hk : 1 ≤ k) (he : k+h = d+1) :
          volume (m-(d+1)+k) h ≤ exp (4 * ∑ i ∈ range d, c i) := by
        rw [show m-(d+1)+k = m-h by omega]
        exact (ih h (by omega) (by omega) (fun i hi => hl i (by omega))).trans
          (mono (by omega : h ≤ d))
      refine (volume_step (exp_pos _).le later ha hb).trans ?_
      rw [sum_range_succ, mul_add, exp_add]
      have hstep := Real.add_one_le_exp (4*c d)
      change _ + c d * _ ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hstep
        (exp_pos (4 * ∑ i ∈ range d, c i)).le]

end Erdos125
