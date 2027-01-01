module

public import Solution.Bounds
public import Solution.Compression
public import Solution.Curve

/-! # Erdős 125, positive upper density -/

@[expose] public section
namespace Erdos125
open Filter

theorem sparse_starts : SparseStarts := translated_count.sparse

theorem summable_charges : Summable fun s => charge s (horizon s) :=
  summable_of_counts sparse_starts (compression translated_count)

theorem bounded_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ m ≥ L, total m (width m) ≤ C :=
  total_of_summable summable_charges

theorem large_denominators :
    ∃ C : ℕ, ∀ L : ℕ, ∃ m ≥ L, tail m (width m) ≤ (C:ℝ) := by
  obtain ⟨C, _, good⟩ := bounded_energy
  refine ⟨⌈C⌉₊, fun L => ?_⟩
  obtain ⟨m, hm, ht⟩ := good L
  exact ⟨m, hm, (tail_le_total ..).trans (ht.trans (Nat.le_ceil _))⟩

theorem collision_bound : CollisionBound := by
  obtain ⟨C, hC, good⟩ := bounded_energy
  refine ⟨2*⌈C⌉₊, by positivity, fun L => ?_⟩
  obtain ⟨m, hm, ht⟩ := good L
  have hn := width_le m
  have hL := hm.trans (Nat.lt_pow_self (by decide : 1 < 3)).le
  refine ⟨m,width m,hL.trans (Nat.le_add_right _ _),?_⟩
  have hc := mul_le_mul_of_nonneg_right (ht.trans (Nat.le_ceil _))
    (by positivity : (0:ℝ) ≤ 4^(m+width m))
  rw [total_collisions hn] at hc
  have he : 3^m * collisions m (width m) ≤ ⌈C⌉₊*4^(m+width m) := by exact_mod_cast hc
  calc
    _ ≤ 2 * 3^m * collisions m (width m) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 he

open scoped Pointwise

/-- The sum of the two digit sets occupies a positive fraction of
the initial segment along arbitrarily large cutoffs. -/
theorem positive_upper_density :
    let A := {n : ℕ | (Nat.digits 3 n).toFinset ⊆ {0, 1}}
    let B := {n : ℕ | (Nat.digits 4 n).toFinset ⊆ {0, 1}}
    0 < limsup (fun N : ℕ => (((A + B) ∩ Set.Iio N).ncard : ℝ) / N) atTop := by
  obtain ⟨_, hc, good⟩ := bounded_energy
  exact positive_upper_density_of_total hc good

end Erdos125
