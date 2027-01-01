module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

/-!
# Erdős 125 · Positive upper density

A and B consist of nonnegative integers with only digits 0 and 1 in bases
3 and 4, respectively. We count distinct sums strictly below N, including
zero. The limsup asks for a positive proportion along arbitrarily large
cutoffs. It makes no assertion about the lower density.
-/

open Filter
open scoped Pointwise

/-- The pointwise sum of the two digit sets has positive upper natural density. -/
public theorem Erdos125.positive_upper_density :
    let A := {n : ℕ | (Nat.digits 3 n).toFinset ⊆ {0, 1}}
    let B := {n : ℕ | (Nat.digits 4 n).toFinset ⊆ {0, 1}}
    0 < limsup (fun N : ℕ => (((A + B) ∩ Set.Iio N).ncard : ℝ) / N) atTop := by
  sorry
