module

public import Solution.Sampling

/-! # Digit changes, subdivision costs, and entropy -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real

/-!
## Coding orbits by their rounding errors

In either base the next nearest integer differs from the prediction
by at most two. Any nonzero correction costs a definite
factor in the cosine product.
-/

def correction (b : ℕ) (x : ℝ) := round (b*x) - b * round x

theorem correction_mem {b : ℕ} (hb : b ≤ 4) (x : ℝ) : correction b x ∈ Icc (-2:ℤ) 2 := by
  have hx := abs_le.mp (abs_sub_round x)
  have hy := abs_le.mp (abs_sub_round (b*x))
  have hb' : (b:ℝ) ≤ 4 := by exact_mod_cast hb
  have hn : 0 ≤ (b:ℝ) := by positivity
  have h : -(3:ℝ) < correction b x ∧ (correction b x : ℝ) < 3 := by
    unfold correction
    push_cast
    constructor <;> nlinarith
  have : -(3:ℤ) < correction b x ∧ correction b x < 3 := by exact_mod_cast h
  rw [mem_Icc]
  omega

theorem correction_cost {b : ℕ} (hb : b ≤ 4) (x : ℝ) (h : correction b x ≠ 0) : weight x ≤ 7/8 := by
  have hl : 1/8 ≤ |x - round x| := by
    by_contra! ht
    have hx := abs_lt.mp ht
    have hy := abs_le.mp (abs_sub_round (b*x))
    have hb' : (b:ℝ) ≤ 4 := by exact_mod_cast hb
    have hn : 0 ≤ (b:ℝ) := by positivity
    have he : -(1:ℝ) < correction b x ∧ (correction b x : ℝ) < 1 := by
      unfold correction
      push_cast
      constructor <;> nlinarith
    have : -(1:ℤ) < correction b x ∧ correction b x < 1 := by exact_mod_cast he
    omega
  have hp := Real.pi_pos
  have hu := mul_le_mul_of_nonneg_left (abs_sub_round x) (by positivity : 0 ≤ 2*π)
  have hd := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*π)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (x := π/4)
    (y := 2*π*|x - round x|) (by positivity) (by linarith) (by linarith)
  rw [← abs_of_pos (by positivity : 0 < 2*π), ← abs_mul, Real.cos_abs,
    mul_sub, show 2*π*(round x:ℝ) = (↑(2*round x):ℝ)*π by push_cast; ring,
    Real.cos_sub_int_mul_pi, zpow_mul, show (-1:ℝ)^(2:ℤ) = 1 by norm_num, one_zpow, one_mul,
    mul_assoc, Real.cos_two_mul, Real.cos_pi_div_four] at hc
  have hs : √2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold weight
  linarith

def code (b m : ℕ) (x : ℝ) (i : Fin m) := correction b (x * b^i.val)

theorem code_separates {b m : ℕ} {x y : ℝ} (h : code b m x = code b m y) :
    |(x - round x) - (y - round y)| * (b:ℝ)^m ≤ 1 := by
  have eq (i : ℕ) (hi : i ≤ m) :
      (↑(round (x*(b:ℝ)^i)) : ℝ) - round (y*(b:ℝ)^i) =
        ((round x : ℝ) - round y) * (b:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have d := congrFun h ⟨i, hi⟩
      simp only [code, correction] at d
      have dd := congrArg (Int.cast : ℤ → ℝ) d
      push_cast at dd
      rw [pow_succ, show x*((b:ℝ)^i*b) = b*(x*(b:ℝ)^i) by ring,
        show y*((b:ℝ)^i*b) = b*(y*(b:ℝ)^i) by ring]
      have hrec := congrArg (· * (b:ℝ)) (ih (by omega))
      linarith
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^m), ← abs_mul]
  have hx := abs_le.mp (abs_sub_round (x*(b:ℝ)^m))
  have hy := abs_le.mp (abs_sub_round (y*(b:ℝ)^m))
  exact abs_le.mpr (by constructor <;> linarith [eq m le_rfl])

def alphabet (m : ℕ) := Fintype.piFinset (fun _ : Fin m => Icc (-2:ℤ) 2)

def symbolMass (z : ℝ) (d : ℤ) := if d = 0 then 1 else z

def codeMass {m : ℕ} (z : ℝ) (p : Fin m → ℤ) := ∏ i, symbolMass z (p i)

theorem codeMass_sum (m : ℕ) (z : ℝ) :
    ∑ p ∈ alphabet m, codeMass z p = (1 + 4*z)^m := by
  have hs : ∑ d ∈ Icc (-2:ℤ) 2, symbolMass z d = 1 + 4*z := by
    rw [show Icc (-2:ℤ) 2 = {-2,-1,0,1,2} by decide]
    norm_num [symbolMass]
    ring
  unfold alphabet codeMass
  rw [sum_prod_piFinset]
  simp [hs]

theorem codeMass_nonneg {m : ℕ} {z : ℝ} (hz : 0 ≤ z) (p : Fin m → ℤ) :
    0 ≤ codeMass z p :=
  prod_nonneg fun _ _ => by unfold symbolMass; split <;> positivity

/-!
## A probability distribution on the subdivision tree

Pass the mass of a parent to its children in proportion to their
remaining prices. This realizes the price at the roots while respecting
the cell bound simultaneously at every depth.
-/

def nodes (n : ℕ) := Ico (3^(n-1)) (3^n)

def children (f : ℕ → ℝ) (a : ℕ) := ∑ j ∈ range 3, f (a*3+j)

/-- The distributions at all levels are marginals of the same law. -/
structure TreeLaw (L : ℕ) (p : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ n, n ≤ L → ∀ a, 0 ≤ p n a
  total : ∀ n, 1 ≤ n → n ≤ L → ∑ a ∈ nodes n, p n a = 1
  split : ∀ n, 1 ≤ n → n < L → ∀ a, children (p (n+1)) a = p n a

private def budget (s L n a : ℕ) := price s (L-n) n a

private def flow (s L : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, a => budget s L 1 a
  | n+2, a =>
    flow s L (n+1) (a/3) / children (budget s L (n+2)) (a/3) * budget s L (n+2) a

private theorem room (s : ℕ) {L n : ℕ} (h : n < L) (a : ℕ) :
    budget s L n a ≤ children (budget s L (n+1)) a := by
  unfold budget
  rw [show L-n = L-(n+1)+1 by omega, price]
  exact min_le_right _ _

private theorem fits (s L n a : ℕ) (hn : n ≤ L) :
    0 ≤ flow s L n a ∧ flow s L n a ≤ budget s L n a := by
  induction n generalizing a with
  | zero => exact ⟨le_rfl, price_nonneg ..⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨price_nonneg .., le_rfl⟩
    | succ n =>
      rw [flow]
      obtain ⟨hl,hu⟩ := ih (a/3) (by omega)
      have hp : 0 ≤ children (budget s L (n+2)) (a/3) :=
        sum_nonneg fun _ _ => price_nonneg ..
      have hb : 0 ≤ budget s L (n+2) a := price_nonneg ..
      refine ⟨mul_nonneg (div_nonneg hl hp) hb, ?_⟩
      exact mul_le_of_le_one_left hb (div_le_one_of_le₀ (hu.trans (room s (show n+1 < L by omega) _)) hp)

private theorem conserves (s : ℕ) {L n : ℕ} (hn : 1 ≤ n) (h : n < L) (a : ℕ) :
    children (flow s L (n+1)) a = flow s L n a := by
  obtain _ | n := n
  · omega
  have he (j : ℕ) (hj : j ∈ range 3) : (a*3+j)/3 = a := by
    have := mem_range.mp hj
    omega
  rw [children, sum_congr rfl (fun j hj => by rw [flow, he j hj] :
    ∀ j ∈ range 3, flow s L (n+2) (a*3+j) = _ / _ * budget s L (n+2) (a*3+j)), ← mul_sum]
  have hb := (fits s L (n+1) a h.le).2.trans (room s h a)
  by_cases hz : children (budget s L (n+2)) a = 0
  · rw [hz, div_zero, zero_mul]
    exact le_antisymm (fits s L (n+1) a h.le).1 (hb.trans_eq hz)
  · exact div_mul_cancel₀ _ hz

private theorem node_sum (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ nodes (n+1), f a = ∑ a ∈ nodes n, children f a := by
  simp only [nodes, Nat.add_sub_cancel, pow_succ 3 n]
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hn, pow_succ]
  exact sum_blocks _ _ _ _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Evaluate a statistic of a prefix using the distribution at the leaves. -/
theorem TreeLaw.prefix {L : ℕ} {p : ℕ → ℕ → ℝ} (hp : TreeLaw L p)
    {n : ℕ} (hn : 1 ≤ n) (hl : n ≤ L) (f : ℕ → ℝ) :
    ∑ a ∈ nodes n, p n a * f a = ∑ a ∈ nodes L, p L a * f (a / 3^(L-n)) := by
  suffices h : ∀ m, n ≤ m → m ≤ L →
      ∑ a ∈ nodes n, p n a * f a = ∑ a ∈ nodes m, p m a * f (a / 3^(m-n)) from h L hl le_rfl
  intro m hm hL
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [ih (by omega), node_sum _ (by omega : 1 ≤ m)]
    refine sum_congr rfl fun a _ => ?_
    rw [← hp.split m (by omega) hL, children, sum_mul]
    apply sum_congr rfl
    intro j hj
    have he : (a*3+j)/3 = a := by have := mem_range.mp hj; omega
    dsimp only
    rw [show m+1-n = m-n+1 by omega, pow_succ', ← Nat.div_div_eq_div_mul, he]

theorem law_of_charge {s L : ℕ} (hc : 0 < charge s L) :
    ∃ p, TreeLaw L p ∧ ∀ n, 1 ≤ n → n ≤ L → ∀ a, p n a * charge s L ≤ cell s n a := by
  let p (n a : ℕ) := flow s L n a / charge s L
  have split (n : ℕ) (hn : 1 ≤ n) (h : n < L) (a : ℕ) :
      children (p (n+1)) a = p n a := by
    unfold children p
    rw [← sum_div, ← conserves s hn h a]
    rfl
  refine ⟨p, ⟨fun n h a => div_nonneg (fits s L n a h).1 hc.le, ?_, split⟩, ?_⟩
  · intro n hn hnL
    induction n, hn using Nat.le_induction with
    | base =>
      unfold nodes p
      rw [← sum_div, pow_one, Nat.sub_self, pow_zero]
      exact div_self hc.ne'
    | succ n hn ih =>
      rw [← ih (by omega)]
      rw [node_sum _ hn]
      exact sum_congr rfl fun a _ => split n hn hnL a
  · intro n _ hn a
    unfold p
    rw [div_mul_cancel₀ _ hc.ne']
    exact (fits s L n a hn).2.trans (price_le_cell ..)

/-!
## The cost of a prefix

Mix a small constant into each cosine square before taking logarithms.
The resulting cost varies by a bounded amount on a cell, and every
nonzero correction contributes at least 1/16.
-/

def soft (x : ℝ) := (1 + 49 * weight x) / 50

theorem soft_pos (x : ℝ) : 0 < soft x := by
  unfold soft weight
  positivity

private theorem log_ratio_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log x - log y) * y ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  simpa [sub_mul, hy.ne'] using mul_le_mul_of_nonneg_right h hy.le

private theorem weight_le_exp (x : ℝ) : weight x ≤ exp (50/49 * log (soft x)) := by
  rcases (show 0 ≤ weight x from sq_nonneg _).eq_or_lt with he | hp
  · exact he.symm.le.trans (exp_pos _).le
  rw [← log_le_log_iff hp (exp_pos _), log_exp]
  have h₁ := log_ratio_le hp (soft_pos x)
  have h₂ := log_ratio_le one_pos (soft_pos x)
  rw [log_one] at h₂
  apply le_of_mul_le_mul_right _ (soft_pos x)
  linarith [show 50 * soft x = 1 + 49 * weight x by unfold soft; ring]

private theorem soft_variation (x y : ℝ) :
    -log (soft x) ≤ -log (soft y) + 49*π*|x-y| := by
  apply le_of_mul_le_mul_right _ (soft_pos x)
  have h := log_ratio_le (soft_pos y) (soft_pos x)
  have he : soft y - soft x ≤ 49*π*|x-y|/50 := by
    unfold soft
    have hv := variation y x
    rw [abs_sub_comm] at hv
    linarith
  have hl : 1/50 ≤ soft x := by unfold soft; linarith [show 0 ≤ weight x from sq_nonneg _]
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 49*π*|x-y| by positivity)]

def cost (b n : ℕ) (x : ℝ) := ∑ i ∈ range n, -log (soft (x*b^i))

theorem product_le_exp (b n : ℕ) (x : ℝ) :
    product b n x ≤ exp (-(50/49) * cost b n x) := by
  unfold cost
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro i _
  rw [neg_mul_neg]
  exact weight_le_exp _

theorem cost_variation {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (x y : ℝ) :
    cost b n x ≤ cost b n y + 49*π*|x-y| *b^n := by
  induction n with
  | zero => simp [cost]; positivity
  | succ n ih =>
    have h := soft_variation (x*b^n) (y*b^n)
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^n)] at h
    rw [cost, cost, sum_range_succ, sum_range_succ, pow_succ]
    unfold cost at ih
    have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
    linarith [mul_le_mul_of_nonneg_left hb'
      (show 0 ≤ 49*π*|x-y| *(b:ℝ)^n by positivity)]

def expense (s n : ℕ) (x : ℝ) :=
  cost 3 n x + cost 4 (span s n) (ratio s * x)

theorem expense_variation (s n : ℕ) (x y : ℝ) :
    expense s n x ≤ expense s n y + 98*π*(|x-y| * 3^n) := by
  have hr : 0 < ratio s := by linarith [(ratio_bounds s).1]
  have h₃ := cost_variation (by decide : 2 ≤ 3) n x y
  have h₄ := cost_variation (by decide : 2 ≤ 4) (span s n) (ratio s*x) (ratio s*y)
  rw [← mul_sub, abs_mul, abs_of_pos hr] at h₄
  have hs := (div_le_iff₀ (by positivity : (0:ℝ) < 3^n)).mp
    ((ratio_shift s n).le.trans (ratio_bounds _).2)
  push_cast at h₃ h₄
  unfold expense
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ π*|x-y| by positivity)]

theorem cell_le_exp (s n a : ℕ) :
    cell s n a ≤ exp (100*π - 50/49 * expense s n (a / (3:ℝ)^n)) := by
  apply csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image _)
  rintro _ ⟨x,hx,rfl⟩
  have hd : |(a:ℝ)/3^n - x/3^n| ≤ 1/3^n := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^n)]
    exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
      (by positivity)
  rw [window, mul_div_assoc]
  refine (mul_le_mul (product_le_exp ..) (product_le_exp ..)
    (product_nonneg ..) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have he := expense_variation s n (a/3^n) (x/3^n)
  unfold expense at he ⊢
  linarith [mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (by positivity)).mp hd) pi_pos.le]

/-- The number of nonzero rounding corrections along a base-b orbit. -/
def changes (b n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, if correction b (x*b^i) = 0 then (0:ℕ) else 1

def activity (s n : ℕ) (x : ℝ) :=
  changes 3 n x + changes 4 (span s n) (ratio s * x)

theorem changes_mono (b : ℕ) (x : ℝ) : Monotone (fun n => changes b n x) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

theorem span_mono (s : ℕ) : Monotone (span s) :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.log_mono_right
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h s))) _

theorem activity_mono (s : ℕ) (x : ℝ) : Monotone (fun n => activity s n x) :=
  fun _ _ h => Nat.add_le_add (changes_mono _ _ h) (changes_mono _ _ (span_mono _ h))

private theorem changes_le {b m n : ℕ} (hb : b ≤ 4) (hm : m ≤ n) (x : ℝ) :
    (changes b m x : ℝ) ≤ 16 * cost b n x := by
  refine (Nat.cast_le.mpr (changes_mono b x hm)).trans ?_
  dsimp only
  rw [changes, Nat.cast_sum, cost, mul_sum]
  apply sum_le_sum
  intro i _
  let y := x*(b:ℝ)^i
  have h := log_le_sub_one_of_pos (soft_pos y)
  unfold soft at h
  change (↑(if correction b y = 0 then (0:ℕ) else 1) : ℝ) ≤ 16 * -log (soft y)
  unfold soft
  split
  · push_cast
    linarith [show weight y ≤ 1 from cos_sq_le_one _]
  · push_cast
    linarith [correction_cost hb y ‹_›]

theorem activity_le {s m n : ℕ} (hm : m ≤ n) (x : ℝ) :
    (activity s m x : ℝ) ≤ 16 * expense s n x := by
  rw [activity, Nat.cast_add, expense, mul_add]
  exact add_le_add (changes_le (by decide) hm _) (changes_le le_rfl (span_mono _ hm) _)

/-- Minimum combined changes on the outer two thirds, at a shorter depth. -/
def defect (s k : ℕ) :=
  sInf (activity s k '' Set.Icc (1/3:ℝ) 1)

theorem defect_le_leaf {s k m n a : ℕ} (hn : 1 ≤ n) (hk : k ≤ m) (ha : a ∈ nodes n) :
    (defect s k : ℝ) ≤ 16 * expense s m (a / (3:ℝ)^n) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  have hx : (a:ℝ)/3^n ∈ Set.Icc (1/3:ℝ) 1 := by
    rw [Set.mem_Icc, div_le_div_iff₀ (by norm_num) (by positivity),
      div_le_iff₀ (by positivity), one_mul]
    have hh : 3^n ≤ a*3 := by
      simpa only [← pow_succ, Nat.sub_add_cancel hn] using Nat.mul_le_mul_right 3 hl
    exact_mod_cast And.intro hh hu.le
  exact (Nat.cast_le.mpr (Nat.sInf_le (Set.mem_image_of_mem (activity s k) hx))).trans
    (activity_le hk _)

theorem defect_le {s k n a : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (ha : a ∈ nodes n) :
    (defect s k : ℝ) ≤ 16 * expense s n (a / (3:ℝ)^n) := by
  exact defect_le_leaf hn hk ha

/-!
## Entropy at every long prefix

If the minimum subdivision cost is too large, the same distribution
must have high entropy relative to its expected cost at every depth
from k through L. All estimates here are finite.
-/

def entropy (n : ℕ) (p : ℕ → ℝ) := ∑ a ∈ nodes n, p a * (-log (p a))

def meanCost (s n : ℕ) (p : ℕ → ℝ) :=
  ∑ a ∈ nodes n, p a * expense s n (a / (3:ℝ)^n)

/-- A pointwise information bound, including prefixes of probability zero. -/
def Capped (s n : ℕ) (p : ℕ → ℝ) :=
  ∀ a ∈ nodes n, p a ≤ exp (-(99/98) * expense s n (a / (3:ℝ)^n))

def Persistent (s k L : ℕ) : Prop :=
  ∃ p, TreeLaw L p ∧ ∀ n, 1 ≤ n → k ≤ n → n ≤ L → Capped s n (p n)

theorem Capped.excess {s n : ℕ} {p : ℕ → ℝ} (h : Capped s n p) (hp : ∀ a, 0 ≤ p a) :
    99/98 * meanCost s n p ≤ entropy n p := by
  rw [meanCost, entropy, mul_sum]
  apply sum_le_sum
  intro a ha
  rcases (hp a).eq_or_lt with hz | hpos
  · simp [← hz]
  have hu := log_le_log hpos (h a ha)
  rw [log_exp] at hu
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hpos.le

theorem charge_of_compression {s k L : ℕ} (h : ¬ Persistent s k L) :
    charge s L ≤ exp (100*π - defect s k / 1600) := by
  by_contra! hc
  obtain ⟨p,hp,cap⟩ := law_of_charge ((exp_pos _).trans hc)
  apply h
  refine ⟨p, hp, fun n hn hk hl a ha => ?_⟩
  rcases (hp.nonneg n hl a).eq_or_lt with hz | hpos
  · exact hz.symm.le.trans (exp_pos _).le
  rw [← log_le_log_iff hpos (exp_pos _), log_exp]
  have he := log_le_log (mul_pos hpos ((exp_pos _).trans hc))
    ((cap n hn hl a).trans (cell_le_exp ..))
  rw [log_mul hpos.ne' ((exp_pos _).trans hc).ne', log_exp] at he
  have hu := log_lt_log (exp_pos _) hc
  rw [log_exp] at hu
  linarith [defect_le (s := s) hn hk ha, Nat.cast_nonneg (α := ℝ) (defect s k)]

/-- The tilted partition sum on the annulus. -/
def partition (s n : ℕ) :=
  ∑ a ∈ nodes n, exp (-expense s n (a / (3:ℝ)^n))

private theorem gibbs_term (x y : ℝ) (hx : 0 ≤ x) :
    x * (-log x) ≤ x * y + exp (-y) - x := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he, (exp_pos _).le]
  have h := log_le_sub_one_of_pos (div_pos (exp_pos (-y)) hp)
  rw [log_div (exp_pos _).ne' hp.ne', log_exp] at h
  have hu := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hu
  linarith

theorem entropy_bound {s n : ℕ} {p : ℕ → ℝ}
    (hp : ∀ a, 0 ≤ p a) (ht : ∑ a ∈ nodes n, p a = 1) {B : ℝ}
    (hb : partition s n ≤ exp B) :
    entropy n p ≤ meanCost s n p + B := by
  have h := sum_le_sum (s := nodes n) fun a _ =>
    gibbs_term (p a) (expense s n (a / (3:ℝ)^n) + B) (hp a)
  simp_rw [neg_add, exp_add, mul_add] at h
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ht, ← sum_mul] at h
  have hu := mul_le_mul_of_nonneg_right hb (exp_pos (-B)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at hu
  unfold partition at hu
  unfold entropy meanCost
  linarith

/-!
## Runs without corrections

After k ternary steps with no corrections in either base, the two
rounded endpoints are multiples of the corresponding powers. They
approximate each other to within one on the final grid.
-/

theorem round_quiet {b l n : ℕ} {x : ℝ} (hl : l ≤ n)
    (he : changes b n x = changes b l x) :
      (round (x*b^n) : ℝ) = round (x*b^l) * (b:ℝ)^(n-l) := by
  induction n,hl using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hm := changes_mono b x hn
    change changes b l x ≤ changes b n x at hm
    rw [changes, sum_range_succ] at he
    change changes b n x + _ = _ at he
    split at he
    · rename_i hz
      have hu := congrArg (Int.cast : ℤ → ℝ) (sub_eq_zero.mp hz)
      push_cast at hu
      rw [show x*(b:ℝ)^(n+1) = b*(x*b^n) by ring, hu, ih (by omega),
        show n+1-l = n-l+1 by omega, pow_succ]
      ring
    · omega

private theorem no_change {b l n : ℕ} {x : ℝ} (hl : l ≤ n)
    (he : changes b n x = changes b l x) :
    ∃ u : ℤ, |x * b^n - u * (b:ℝ)^(n-l)| ≤ 1/2 := by
  exact ⟨round (x*b^l), by rw [← round_quiet hl he]; exact abs_sub_round _⟩

def Aligned (s l n a : ℕ) : Prop :=
  ∃ u v : ℤ, |(a:ℝ) - u * (3:ℝ)^(n-l)| ≤ 1 ∧
    |ratio (s+n) * (u * (3:ℝ)^(n-l)) - v * (4:ℝ)^(span s n - span s l)| ≤ 1

theorem aligned_of_quiet {s l n a : ℕ} {x : ℝ} (hl : l ≤ n)
    (ha : (a:ℝ) ≤ x*3^n) (hb : x*3^n ≤ a+1)
    (he : activity s n x = activity s l x) : Aligned s l n a := by
  have ht : changes 3 l x ≤ changes 3 n x := changes_mono _ _ hl
  have hf : changes 4 (span s l) (ratio s*x) ≤ changes 4 (span s n) (ratio s*x) :=
    changes_mono _ _ (span_mono _ hl)
  unfold activity at he
  obtain ⟨u,hu⟩ := no_change (b := 3) (x := x) hl (by omega)
  obtain ⟨v,hv⟩ := no_change (b := 4) (x := ratio s*x) (span_mono s hl) (by omega)
  push_cast at hu hv
  refine ⟨u,v,?_,?_⟩
  · have hh : |(a:ℝ) - u * (3:ℝ)^(n-l)| < 2 :=
      abs_lt.mpr (by constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2])
    have hi : |(a:ℤ) - u * (3:ℤ)^(n-l)| < 2 := by exact_mod_cast hh
    have hj : |(a:ℤ) - u * (3:ℤ)^(n-l)| ≤ 1 := by omega
    exact_mod_cast hj
  · have hr : 0 < ratio (s+n) := by linarith [(ratio_bounds (s+n)).1]
    have ht := mul_le_mul (ratio_bounds (s+n)).2 hu (abs_nonneg _) zero_le_one
    have eq : ratio (s+n) * (x*3^n) = ratio s*x*4^span s n := by
      rw [← ratio_shift]
      field_simp
    rw [← abs_of_pos hr, ← abs_mul, mul_sub, eq] at ht
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
      (abs_le.mp hv).1,(abs_le.mp hv).2])

end Erdos125
