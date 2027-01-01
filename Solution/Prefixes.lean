module

public import Solution.Moments
public import Solution.Records

/-! # Aligned prefixes of a persistent law -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-!
## Locating a block with simultaneous alignment

The entropy bound controls the expected number of corrections on the
full word. Keep the mass of the leaves that make no correction on a
block, before passing to the weaker test on the prefix grid.
-/

section
open scoped Classical

def alignedSum (s l n : ℕ) :=
  ∑ a ∈ nodes n with Aligned s l n a, exp (-(99/98) * expense s n (a / (3:ℝ)^n))

private def expected (s L : ℕ) (p : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ nodes L, p j * activity s n (j / (3:ℝ)^L)

theorem prefix_bounds {L n : ℕ} (hn : n ≤ L) (j : ℕ) :
    (↑(j / 3^(L-n) : ℕ) : ℝ) ≤ j / (3:ℝ)^L * 3^n ∧
    j / (3:ℝ)^L * 3^n < ↑(j / 3^(L-n) : ℕ) + 1 := by
  let d := 3^(L-n)
  have hd : 0 < d := by unfold d; positivity
  have he : j / (3:ℝ)^L * 3^n = j / (d:ℝ) := by
    unfold d
    push_cast
    rw [show (3:ℝ)^L = 3^(L-n) * 3^n by rw [← pow_add, Nat.sub_add_cancel hn]]
    field_simp
  rw [he, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  exact_mod_cast And.intro (Nat.div_mul_le_self j d) (by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ j hd : j < (j / d + 1)*d)

def quietMass (s L l n : ℕ) (p : ℕ → ℝ) :=
  ∑ j ∈ nodes L with activity s n ((j:ℕ) / (3:ℝ)^L) = activity s l ((j:ℕ) / (3:ℝ)^L), p j

theorem quiet_le_aligned {s L l n : ℕ} {p : ℕ → ℕ → ℝ} (hp : TreeLaw L p)
    (hl : l ≤ n) (hn : 1 ≤ n) (hL : n ≤ L) (hc : Capped s n (p n)) :
    quietMass s L l n (p L) ≤ alignedSum s l n := by
  let f (a : ℕ) : ℝ := if Aligned s l n a then 1 else 0
  have hq : ∑ a ∈ nodes n, p n a * f a ≤ alignedSum s l n := by
    rw [alignedSum, sum_filter]
    refine sum_le_sum fun a ha => ?_
    unfold f
    split
    · simpa using hc a ha
    · simp
  rw [hp.prefix hn hL] at hq
  refine le_trans ?_ hq
  rw [quietMass, sum_filter]
  apply sum_le_sum
  intro j _
  have h := prefix_bounds hL j
  unfold f
  split
  · rename_i he
    rw [ite_eq_left (aligned_of_quiet hl h.1 h.2.le he), mul_one]
  · exact mul_nonneg (hp.nonneg _ le_rfl _) (by split <;> simp)

private theorem block_bound {s L l n : ℕ} {p : ℕ → ℕ → ℝ} (hp : TreeLaw L p)
    (hl : l ≤ n) (hn : 1 ≤ L) :
    1 + expected s L (p L) l ≤ quietMass s L l n (p L) + expected s L (p L) n := by
  rw [quietMass, sum_filter]
  rw [← hp.total L hn le_rfl, expected, expected, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  let x := j / (3:ℝ)^L
  have hm : activity s l x ≤ activity s n x := activity_mono s x hl
  have hj := hp.nonneg L le_rfl j
  split
  · rename_i he
    rw [he]
  · rename_i he
    change activity s n x ≠ activity s l x at he
    have ht : 1 + (activity s l x : ℝ) ≤ activity s n x := by
      exact_mod_cast (show 1 + activity s l x ≤ activity s n x by omega)
    simpa only [zero_add, mul_add, mul_one] using mul_le_mul_of_nonneg_left ht hj

private theorem expected_le {s L n : ℕ} {p : ℕ → ℕ → ℝ} (hp : TreeLaw L p)
    (hn : n ≤ L) : expected s L (p L) n ≤ 16 * meanCost s L (p L) := by
  rw [meanCost, mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (16:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hp.nonneg _ le_rfl j)
  exact activity_le hn _

/-- Only the final cap is needed to locate a quiet block. -/
theorem TreeLaw.quiet_blocks {s L a b q : ℕ} {p : ℕ → ℕ → ℝ} (hp : TreeLaw L p)
    (hL : 1 ≤ L) (hc : Capped s L (p L)) (hl : a+q*b ≤ L)
    (hZ : partition s L ≤ exp (q / 6272)) :
    3/4 * (q:ℝ) ≤ ∑ j ∈ range q, quietMass s L (a+j*b) (a+(j+1)*b) (p L) := by
  have hsum (r : ℕ) (hr : r ≤ q) : (r:ℝ) ≤
      (∑ j ∈ range r, quietMass s L (a+j*b) (a+(j+1)*b) (p L)) + expected s L (p L) (a+r*b) := by
    induction r with
    | zero =>
      simp only [Nat.cast_zero, range_zero, sum_empty, zero_add]
      exact sum_nonneg fun i _ => mul_nonneg (hp.nonneg L le_rfl i) (Nat.cast_nonneg _)
    | succ r ih =>
      have hb := block_bound (s := s) hp
        (Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_succ r)) a) hL
      rw [sum_range_succ, Nat.cast_succ]
      linarith [ih (by omega)]
  have hg := entropy_bound (hp.nonneg L le_rfl) (hp.total L (by omega) le_rfl) hZ
  have he := hc.excess (hp.nonneg _ le_rfl)
  linarith [hsum q le_rfl, expected_le (s := s) hp hl]

theorem Persistent.aligned_blocks {s L k a b q : ℕ} (h : Persistent s k L)
    (hk : 0 < k) (hs : k ≤ a+b) (hq : 0 < q) (hl : a+q*b ≤ L)
    (hZ : partition s L ≤ exp (q / 6272)) :
    3/4 * (q:ℝ) ≤ ∑ j ∈ range q, alignedSum s (a+j*b) (a+(j+1)*b) := by
  obtain ⟨p,hp,hc⟩ := h
  have hkl : k ≤ L :=
    hs.trans ((Nat.add_le_add_left (Nat.le_mul_of_pos_left b hq) a).trans hl)
  refine (hp.quiet_blocks (hk.trans_le hkl) (hc _ (hk.trans_le hkl) hkl le_rfl) hl hZ).trans ?_
  apply sum_le_sum
  intro j hj
  have hu := (Nat.add_le_add_left (Nat.mul_le_mul_right b (mem_range.mp hj)) a).trans hl
  have hw := hs.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left b (Nat.succ_pos j)) a)
  exact quiet_le_aligned hp (by gcongr; omega) (hk.trans_le hw) hu (hc _ (hk.trans_le hw) hw hu)

end

/-!
## A necessary alignment test for persistent laws

The block length grows as a fixed positive power. The number of
disjoint blocks absorbs the full cost supplied by the moment bound.
-/

def runLength (L : ℕ) := ⌊(L:ℝ)^(saving/2)⌋₊
def blockCount (L : ℕ) := ⌈6272 * powerCost L⌉₊

theorem horizon_tendsto : Tendsto horizon atTop atTop := by
  have h : Tendsto (fun s : ℕ => Nat.log 3 (s/2+1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (2*3^j)] with s hs
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10/9)).comp h)

theorem blocks_fit :
    ∀ᶠ L : ℕ in atTop, 0 < blockCount L ∧ L.sqrt + blockCount L * runLength L ≤ L := by
  let C := 6272 * (2 + 2*momentConstant)
  have hc : 0 < C := by unfold C momentConstant distortion; positivity
  have ht := (tendsto_rpow_atTop (half_pos saving_pos)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 4, ht.eventually (eventually_ge_atTop (2*(C+1)))]
    with L hl he
  have hl' : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : 0 < (L:ℝ) := by linarith
  let x := (L:ℝ)^(saving/2)
  let y := (L:ℝ)^(1-saving)
  have hx : 0 < x := by unfold x; positivity
  have hy : 1 ≤ y := one_le_rpow hl' (by linarith [saving_le])
  have hxy : y * x * x = L := by
    unfold x y
    rw [← rpow_add hp, ← rpow_add hp, show 1-saving+saving/2+saving/2 = 1 by ring, rpow_one]
  have hq : blockCount L = ⌈C*y⌉₊ := by unfold blockCount powerCost C y; rw [mul_assoc]
  rw [hq]
  have hy' : 0 < y := by linarith
  refine ⟨Nat.ceil_pos.mpr (by positivity), ?_⟩
  have h₁ : 2 * L.sqrt ≤ L := (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr hl)).trans (Nat.sqrt_le L)
  have h₂ : 2 * (⌈C*y⌉₊ * runLength L) ≤ L := by
    have htop : (↑⌈C*y⌉₊:ℝ) ≤ (C+1)*y := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ C*y)]
    have hmul := mul_le_mul htop (Nat.floor_le hx.le) (Nat.cast_nonneg _) (by positivity)
    have hu := mul_le_mul_of_nonneg_right (show 2*(C+1) ≤ x from he)
      (show 0 ≤ y*x by positivity)
    change (↑⌈C*y⌉₊:ℝ) * runLength L ≤ _ at hmul
    exact_mod_cast (by linarith : (2:ℝ) * (↑⌈C*y⌉₊ * (runLength L:ℝ)) ≤ L)
  omega

def alignmentTotal (s L : ℕ) :=
  ∑ j ∈ range (blockCount L), alignedSum s (L.sqrt + j*runLength L)
    (L.sqrt + (j+1)*runLength L)

/-- No moment hypothesis is needed in this test. -/
theorem persistent_alignment :
    ∀ᶠ L : ℕ in atTop, ∀ s : ℕ, Persistent s L.sqrt L →
      3/4 * (blockCount L:ℝ) ≤ alignmentTotal s L := by
  filter_upwards [blocks_fit, partition_power, eventually_gt_atTop 0] with L hfit hp hl
  intro s h
  have he : powerCost L ≤ (blockCount L:ℝ)/6272 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact Nat.le_ceil _
  exact h.aligned_blocks (a := L.sqrt) (b := runLength L) (Nat.sqrt_pos.mpr hl)
    (Nat.le_add_right ..) hfit.1 hfit.2 ((hp s).trans (exp_le_exp.mpr he))

/-! ## Counting aligned prefixes in a unit interval of costs -/
open scoped Classical

def prefixCost (s n a : ℕ) := expense s n (a / (3:ℝ)^n)

def prefixes (s l n r : ℕ) :=
  ((nodes n).filter (Aligned s l n)).filter fun a => ⌊prefixCost s n a⌋₊ = r

private theorem cost_tail :
    ∃ R : ℕ, ∀ T : Finset ℕ, (∀ i ∈ T, R ≤ i) →
      ∑ i ∈ T, exp (-(i:ℝ)/196) < 3/4 := by
  let z := exp (-1/392)
  have hz : 0 < z := exp_pos _
  have hl : z < 1 := exp_lt_one_iff.mpr (by norm_num)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hl).mul_const (∑' i : ℕ, z^i)
  rw [zero_mul] at ht
  obtain ⟨R,hR⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 3/4))).exists
  refine ⟨R,fun T h => lt_of_le_of_lt ?_ hR⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one hz.le hl).sum_le_tsum T (fun _ _ => by positivity))
    (pow_nonneg hz.le R))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have he : exp (-(i:ℝ)/196) = z^i * z^i := by
    unfold z
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hz.le hl.le (h i hi)) (by positivity)

private theorem many_prefixes {s l n r : ℕ} (hn : 0 < n)
    (hh : exp (-(r:ℝ)/196) <
      ∑ a ∈ prefixes s l n r, exp (-(99/98)*prefixCost s n a)) :
    exp (197/196*r) < (prefixes s l n r).card := by
  have hlo (a : ℕ) (ha : a ∈ prefixes s l n r) : (r:ℝ) ≤ prefixCost s n a := by
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    have hd := defect_le (s := s) hn (Nat.zero_le n) (mem_filter.mp ha').1
    rw [← he]
    exact Nat.floor_le (by unfold prefixCost; linarith [Nat.cast_nonneg (α := ℝ) (defect s 0)])

  have ht : exp (-(r:ℝ)/196) < (prefixes s l n r).card * exp (-(99/98)*r) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact hh.trans_le (sum_le_sum fun a ha => exp_le_exp.mpr (by linarith [hlo a ha]))
  rw [← div_lt_iff₀ (exp_pos _), ← exp_sub,
    show -(r:ℝ)/196 - -(99/98)*r = 197/196*r by ring] at ht
  exact ht

/-- A persistent law would require exponentially many aligned prefixes
even after fixing the cost to within one unit. -/
theorem persistent_prefixes :
    ∀ᶠ s : ℕ in atTop, let L := horizon s
      Persistent s L.sqrt L → ∃ l n r : ℕ,
        n = l + runLength L ∧ n ≤ L ∧
        (minimumChanges s : ℝ) < 16*(r+1) ∧
        exp (197/196*r) < (prefixes s l n r).card := by
  obtain ⟨R,hR⟩ := cost_tail
  filter_upwards [horizon_tendsto.eventually persistent_alignment, horizon_tendsto.eventually blocks_fit,
    horizon_tendsto.eventually (eventually_ge_atTop 1),
    minimumChanges_tendsto.eventually (eventually_ge_atTop (16*R))]
      with s hal hfit hsize hmin
  intro L h
  have hi : ∃ j ∈ range (blockCount L), 3/4 ≤
      alignedSum s (L.sqrt+j*runLength L) (L.sqrt+(j+1)*runLength L) := by
    apply exists_le_of_sum_le (nonempty_range_iff.mpr hfit.1.ne')
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    exact hal s h
  obtain ⟨j,hj,hj'⟩ := hi
  let l := L.sqrt+j*runLength L
  let n := L.sqrt+(j+1)*runLength L
  have hn : n = l + runLength L := by unfold n l; rw [Nat.succ_mul, Nat.add_assoc]
  have hk : L.sqrt ≤ n := Nat.le_add_right ..
  have hn' : 0 < n := (Nat.sqrt_pos.mpr hsize).trans_le hk
  have ht : n ≤ L := (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (mem_range.mp hj)) _).trans hfit.2
  let S := (nodes n).filter (Aligned s l n)
  let bin (a) := ⌊prefixCost s n a⌋₊
  have low (r : ℕ) (hr : r ∈ S.image bin) : (minimumChanges s:ℝ) < 16*(r+1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    have he : (minimumChanges s:ℝ) ≤ 16 * prefixCost s n a :=
      defect_le (by omega) hk (mem_filter.mp ha).1
    unfold bin
    linarith [Nat.lt_floor_add_one (prefixCost s n a)]
  have hsum : (∑ r ∈ S.image bin, exp (-(r:ℝ)/196)) <
      ∑ r ∈ S.image bin, ∑ a ∈ prefixes s l n r, exp (-(99/98)*prefixCost s n a) := by
    refine (hR _ (fun r hr => ?_)).trans_le ?_
    · by_contra! hlt
      have he : (16:ℝ)*(r+1) ≤ minimumChanges s := by
        exact_mod_cast (show 16*(r+1) ≤ minimumChanges s by omega)
      exact he.not_gt (low r hr)
    · change 3/4 ≤ ∑ r ∈ S.image bin, ∑ a ∈ S with bin a = r, _
      rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem bin hi)]
      exact hj'
  obtain ⟨r,hr,he⟩ := exists_lt_of_sum_lt hsum
  exact ⟨l,n,r,hn,ht,low r hr,many_prefixes hn' he⟩

end Erdos125
