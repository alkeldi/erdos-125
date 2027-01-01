module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

/-! # Digit blocks and their Fourier energy -/

@[expose] public section
namespace Erdos125

section

/-- Values of the words of length k in base b, allowing leading zeros. -/
def block (b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (({0, 1} : Finset ℕ) ×ˢ block b k).image fun p => p.1 + b * p.2

variable {b : ℕ} (hb : 1 < b)
include hb

/-- Reading the higher digits by division recovers the second coordinate. -/
private theorem read_tail {d : ℕ} (hd : d ∈ ({0, 1} : Finset ℕ)) (x : ℕ) :
    (d + b * x) / b = x := by
  have h : d < b := by simp at hd; omega
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt h, Nat.zero_add]

private theorem prepend_inj (k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + b * p.2)
      (↑(({0, 1} : Finset ℕ) ×ˢ block b k) : Set (ℕ × ℕ)) := by
  rintro ⟨d, x⟩ hp ⟨e, y⟩ hq h
  change d + b * x = e + b * y at h
  have hxy : x = y := by
    have div := congrArg (· / b) h
    rwa [read_tail hb (Finset.mem_product.mp hp).1,
      read_tail hb (Finset.mem_product.mp hq).1] at div
  subst y
  exact Prod.ext (Nat.add_right_cancel h) rfl

theorem card_block (k : ℕ) : (block b k).card = 2 ^ k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Finset.card_image_of_injOn (prepend_inj hb k), Finset.card_product, ih, pow_succ']
    simp

/-- Split a sum by the last digit, keeping the same higher word in both terms. -/
theorem sum_block_succ {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    ∑ x ∈ block b (k+1), f x =
      ∑ x ∈ block b k, (f (b*x) + f (1 + b*x)) := by
  rw [block, Finset.sum_image (prepend_inj hb k), Finset.sum_product_right]
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.zero_add]

theorem block_spec {k x : ℕ} (hx : x ∈ block b k) :
    x < b ^ k ∧ (Nat.digits b x).toFinset ⊆ {0, 1} := by
  induction k generalizing x with
  | zero =>
    simp [block] at hx
    simp [hx]
  | succ k ih =>
    rw [block, Finset.mem_image] at hx
    obtain ⟨⟨d, y⟩, hp, rfl⟩ := hx
    obtain ⟨hd, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨hylt, hyd⟩ := ih hy
    have hdlt : d < b := by simp at hd; omega
    constructor
    · rw [pow_succ']
      exact lt_of_lt_of_le (Nat.add_lt_add_right hdlt (b * y))
        (by rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left b hylt)
    · by_cases h : d = 0 ∧ y = 0
      · simp [h.1, h.2]
      · change (Nat.digits b (d + b * y)).toFinset ⊆ _
        rw [Nat.digits_add b hb d y hdlt (by omega), List.toFinset_cons]
        exact Finset.insert_subset hd hyd

end

/-- Count ordered pairs of representations with the same sum. -/
def collisions (m n : ℕ) : ℕ :=
  (block 3 m).addEnergy (block 4 n)

/-!
## The two digit products on a finite circle

Summing characters modulo q detects equality of sums, provided that all
values lie below q. Each digit contributes a two-term factor to the
Fourier transform. We keep the products unnormalized until the final sum.
-/

noncomputable section

section
open Finset ZMod
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

/-- Squared magnitude contributed by the choice between the digits 0 and 1. -/
def factor (t : ZMod q) : ℝ := Complex.normSq (1 + stdAddChar t)

/-- The squared Fourier transform of the unweighted block. -/
def spectrum (b k : ℕ) (t : ZMod q) : ℝ :=
  ∏ i ∈ range k, factor (t * (b : ZMod q) ^ i)

private def wave (b k : ℕ) (t : ZMod q) : ℂ :=
  ∑ x ∈ block b k, stdAddChar (t * (x : ZMod q))

private theorem wave_succ {b : ℕ} (hb : 1 < b) (k : ℕ) (t : ZMod q) :
    wave b (k+1) t = (1 + stdAddChar t) * wave b k (t * (b : ZMod q)) := by
  unfold wave
  rw [sum_block_succ hb, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_assoc,
    AddChar.map_add_eq_mul, add_mul, one_mul]

private theorem wave_sq {b : ℕ} (hb : 1 < b) (k : ℕ) (t : ZMod q) :
    Complex.normSq (wave b k t) = spectrum b k t := by
  induction k generalizing t with
  | zero => simp [wave, block, spectrum]
  | succ k ih =>
    rw [wave_succ hb, Complex.normSq_mul, ih]
    unfold spectrum
    rw [prod_range_succ']
    simp only [pow_succ', pow_zero, mul_one, mul_assoc, factor]
    rw [mul_comm]

private theorem orthogonal (q : ℕ) [NeZero q] {a b : ℕ} (ha : a < q) (hb : b < q) :
    ∑ t : ZMod q, stdAddChar (t * (a : ZMod q)) * conj (stdAddChar (t * (b : ZMod q))) =
      if a = b then (q : ℂ) else 0 := by
  have hc : 0 < ringChar (ZMod q) := by rw [ringChar_zmod_n]; exact NeZero.pos q
  simp_rw [AddChar.starComp_apply hc, AddChar.inv_apply, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [ZMod.card, sub_eq_zero, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, apply_ite Nat.cast, Nat.cast_zero]

private theorem wave_pair (m n : ℕ) (t : ZMod q) :
    wave 3 m t * wave 4 n t =
      ∑ p ∈ (block 3 m) ×ˢ (block 4 n), stdAddChar (t * ((p.1+p.2 : ℕ) : ZMod q)) := by
  rw [sum_product]
  simp only [wave, sum_mul, mul_sum, Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]

/-- No reduction modulo q identifies two different integer sums. -/
theorem spectrum_sum (m n : ℕ)
    (h : ∀ a ∈ block 3 m, ∀ x ∈ block 4 n, a + x < q) :
    ∑ t : ZMod q, spectrum 3 m t * spectrum 4 n t = (q : ℝ) * collisions m n := by
  let P := block 3 m ×ˢ block 4 n
  have small (p : ℕ × ℕ) (hp : p ∈ P) : p.1 + p.2 < q :=
    h _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  apply Complex.ofReal_injective
  simp only [← wave_sq (by decide : 1 < 3), ← wave_sq (by decide : 1 < 4),
    ← Complex.normSq_mul, wave_pair, Complex.ofReal_sum, ← Complex.mul_conj,
    map_sum, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [collisions, Finset.addEnergy_eq_card_filter, card_filter, sum_product]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_sum, mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [orthogonal q (small r hr) (small p hp)]
  by_cases he : p.1+p.2 = r.1+r.2
  · simp [he]
  · simp [he, Ne.symm he]

/-- Each factor of the normalized transform lies in [0,1]. -/
def weight (x : ℝ) : ℝ := Real.cos (Real.pi * x) ^ 2

def product (b k : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range k, weight (x * (b:ℝ)^i)

theorem product_nonneg (b k : ℕ) (x : ℝ) : 0 ≤ product b k x :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem product_le_one (b k : ℕ) (x : ℝ) : product b k x ≤ 1 :=
  prod_le_one₀ (fun _ _ => sq_nonneg _) (fun _ _ => Real.cos_sq_le_one _)

theorem product_add (b k l : ℕ) (x : ℝ) :
    product b (k+l) x = product b k x * product b l (x * b^k) := by
  simp only [product, prod_range_add, pow_add, mul_assoc]

private theorem factor_cast (a : ℕ) :
    factor (a : ZMod q) = 4 * weight (a / (q:ℝ)) := by
  have h : Complex.normSq (stdAddChar (a : ZMod q)) = 1 := by
    rw [← Complex.sq_norm, stdAddChar_apply, Circle.norm_coe, one_pow]
  rw [factor, Complex.normSq_add, h, Complex.normSq_one, one_mul, Complex.conj_re,
    stdAddChar_apply, toCircle_natCast,
    show 2 * (Real.pi : ℂ) * Complex.I * a / q =
      ((2 * (Real.pi * (a / (q:ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, weight]
  ring

theorem spectrum_cast (b k a : ℕ) :
    spectrum b k (a : ZMod q) = 4^k * product b k (a / (q:ℝ)) := by
  have H (i : ℕ) : factor ((a:ZMod q) * (b:ZMod q)^i) =
      4 * weight (a / (q:ℝ) * (b:ℝ)^i) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, factor_cast, Nat.cast_mul, Nat.cast_pow]
    ring_nf
  simp only [spectrum, H, prod_mul_distrib, prod_const, card_range, product]

private theorem sum_residues (f : ZMod q → ℝ) :
    ∑ a ∈ range q, f a = ∑ t : ZMod q, f t := by
  refine sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (by intros; rfl)
  · intro a ha b hb hab
    simpa only [val_natCast_of_lt (mem_range.mp ha), val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val hab
  · exact fun t _ => ⟨t.val, mem_range.mpr t.val_lt, natCast_zmod_val t⟩

theorem product_sum (m n : ℕ) (h : ∀ a ∈ block 3 m, ∀ x ∈ block 4 n, a + x < q) :
    (∑ a ∈ range q, product 3 m (a / (q:ℝ)) * product 4 n (a / (q:ℝ))) * 4^(m+n) =
      (q:ℝ) * collisions m n := by
  rw [← spectrum_sum m n h, ← sum_residues, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [spectrum_cast, spectrum_cast, pow_add]
  ring

/-- A single digit block on any grid that separates its values. -/
theorem grid_sum {b k : ℕ} (hb : 1 < b) (h : b^k ≤ q) :
    ∑ a ∈ range q, product b k (a/(q:ℝ)) = (q:ℝ)/2^k := by
  have hs : ∑ t : ZMod q, spectrum b k t = (2:ℝ)^k * q := by
    apply Complex.ofReal_injective
    simp only [← wave_sq hb, Complex.ofReal_sum, ← Complex.mul_conj, wave,
      map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    have aux (y : ℕ) (hy : y ∈ block b k) :
        ∑ t : ZMod q, ∑ x ∈ block b k,
          stdAddChar (t * (x:ZMod q)) * conj (stdAddChar (t * (y:ZMod q))) = q := by
      rw [sum_comm]
      refine (sum_congr rfl (fun x hx => orthogonal q ((block_spec hb hx).1.trans_le h)
        ((block_spec hb hy).1.trans_le h))).trans ?_
      simp [hy]
    rw [sum_congr rfl aux, sum_const, nsmul_eq_mul, card_block hb]
    push_cast
    rfl
  rw [← sum_residues] at hs
  simp only [spectrum_cast, ← mul_sum] at hs
  apply mul_left_cancel₀ (show (4:ℝ)^k ≠ 0 by positivity)
  rw [hs, show (4:ℝ) = 2*2 by norm_num, mul_pow]
  field_simp

end

/-!
## From a matched Fourier grid to density

Both blocks fit below 3^m, including their sums. A bounded Fourier
sum on arbitrarily large grids therefore suffices for upper density.
-/
open Finset Filter
open scoped Pointwise

/-- The largest length whose base-four scale is at most 3^m. -/
def width (m : ℕ) : ℕ := Nat.log 4 (3^m)

theorem width_le (m : ℕ) : 4^width m ≤ 3^m :=
  Nat.pow_log_le_self 4 (by positivity)

theorem product_anti {k l : ℕ} (h : k ≤ l) (b : ℕ) (x : ℝ) :
    product b l x ≤ product b k x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [product_add]
  exact mul_le_of_le_one_right (product_nonneg ..) (product_le_one ..)

theorem twice_lt_pow {b k a : ℕ} (hb : 3 ≤ b) (ha : a ∈ block b k) :
    2*a < b^k := by
  induction k generalizing a with
  | zero => simp [block] at ha; simp [ha]
  | succ k ih =>
    rw [block, mem_image] at ha
    obtain ⟨⟨d,x⟩, hp, rfl⟩ := ha
    obtain ⟨hd,hx⟩ := mem_product.mp hp
    have h := Nat.mul_le_mul_left b (show 2*x+1 ≤ b^k from ih hx)
    change 2 * (d+b*x) < b^(k+1)
    simp at hd
    rw [pow_succ']
    rw [mul_add, mul_one, mul_left_comm b 2] at h
    omega

def mass (j n a : ℕ) : ℝ :=
  let x := (a : ℝ) / 3^j
  product 3 j x * product 4 n x

def total (m n : ℕ) : ℝ := ∑ a ∈ range (3^m), mass m n a

private theorem sums_fit {m n : ℕ} (h : 4^n ≤ 3^m)
    (a : ℕ) (ha : a ∈ block 3 m) (x : ℕ) (hx : x ∈ block 4 n) : a + x < 3^m := by
  have := twice_lt_pow (by decide) ha
  have := twice_lt_pow (by decide) hx
  omega

theorem total_collisions {m n : ℕ} (h : 4^n ≤ 3^m) :
    total m n * 4^(m+n) = 3^m * (collisions m n : ℝ) := by
  simpa only [total, mass, Nat.cast_pow, Nat.cast_ofNat] using product_sum m n (sums_fit h)

/-- The actual integer sumset, with no restriction on word lengths. -/
def sumset : Set ℕ :=
  {x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0, 1}} +
  {y : ℕ | (Nat.digits 4 y).toFinset ⊆ {0, 1}}

private theorem sums_below (m n N : ℕ)
    (small : ∀ a ∈ block 3 m, ∀ x ∈ block 4 n, a+x < N) :
    (block 3 m + block 4 n).card ≤ (sumset ∩ Set.Iio N).ncard := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ ((Set.finite_Iio _).inter_of_right _)
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨_, hxd⟩ := block_spec (by decide : 1 < 3) hx
  obtain ⟨_, hyd⟩ := block_spec (by decide : 1 < 4) hy
  exact ⟨Set.add_mem_add hxd hyd, small x hx y hy⟩

/-- The square of the number of word pairs is bounded by support times energy. -/
theorem support_at (m n N : ℕ)
    (small : ∀ a ∈ block 3 m, ∀ x ∈ block 4 n, a+x < N) :
    4 ^ (m+n) ≤ (sumset ∩ Set.Iio N).ncard * collisions m n := by
  have h := Finset.le_card_add_mul_addEnergy (block 3 m) (block 4 n)
  rw [card_block (by decide : 1 < 3), card_block (by decide : 1 < 4),
      ← mul_pow, ← pow_add, ← pow_mul, Nat.mul_comm (m + n), pow_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (sums_below m n N small))

/-- On matched grids the whole sumset block lies below the modulus. -/
theorem matched_support (m : ℕ) :
    (3:ℝ)^m ≤ (sumset ∩ Set.Iio (3^m)).ncard * total m (width m) := by
  have h := width_le m
  have hs := support_at m (width m) (3^m) (sums_fit h)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^(m + width m))
  rw [mul_assoc _ (total ..), total_collisions h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)

theorem positive_upper_density_of_total {C : ℝ} (hc : 0 < C)
    (good : ∀ L : ℕ, ∃ m ≥ L, total m (width m) ≤ C) :
    0 < limsup (fun N : ℕ => ((sumset ∩ Set.Iio N).ncard : ℝ) / N) atTop := by
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / C)
    (le_limsup_of_frequently_le ?_ ?_)
  · apply frequently_atTop.mpr
    intro L
    obtain ⟨m, hm, ht⟩ := good L
    refine ⟨3^m, hm.trans (Nat.lt_pow_self (by decide : 1 < 3)).le, ?_⟩
    change (1 : ℝ) / C ≤ ((sumset ∩ Set.Iio (3^m)).ncard : ℝ) / ↑(3^m : ℕ)
    rw [div_le_div_iff₀ hc (by positivity), one_mul]
    push_cast
    exact (matched_support m).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  · apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
    apply Eventually.of_forall
    intro N
    apply div_le_one_of_le₀ _ (by positivity)
    have hcard := Set.ncard_le_ncard (Set.inter_subset_right (s := sumset))
      (Set.finite_Iio N)
    rw [Set.ncard_Iio_nat] at hcard
    exact_mod_cast hcard

end

end Erdos125
