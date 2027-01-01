module

public import Solution.LocalCosts

/-! # From prefix bounds to summable costs -/

@[expose] public section
noncomputable section
namespace Erdos125

/-!
## Counting the starts with few changes

Group the starts by their exact defect. One fixed exponent in the count
suffices, since the entropy estimate saves twice that exponent.
-/
open Real Finset Filter

/-- A bound uniform in the cutoff, for one fixed exponential rate. -/
def SparseStarts : Prop :=
  ∃ C : ℝ, ∀ N r : ℕ,
    (((range N).filter fun s => minimumChanges s = r).card : ℝ) ≤ C * exp (r / 3200)

/-- At large starts no law respects all the pointwise caps. -/
def Compression : Prop :=
  ∀ᶠ s : ℕ in atTop, ¬ Persistent s (horizon s).sqrt (horizon s)

/-- A count within each dyadic band suffices. Only polynomially many
bands can contain a start with a given number of changes. -/
theorem sparse_starts_of_bands
    (h : ∃ B : ℝ, 0 ≤ B ∧ ∀ j r : ℕ,
      (((Ico (2^j) (2^(j+1))).filter fun s => minimumChanges s ≤ r).card : ℝ) ≤
        B * exp (r / 6400)) : SparseStarts := by
  obtain ⟨B,hB,hcount⟩ := h
  obtain ⟨A,hA,cut⟩ := start_cutoff
  let C := 2*A*12800^2
  refine ⟨1+(C+1)*B,fun N r => ?_⟩
  let T := (range N).filter fun s => minimumChanges s = r
  let f := Nat.log 2
  have hf (s : ℕ) (hs : s ∈ T.erase 0) :
      (f s : ℝ) ≤ C * exp (r / 6400) := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hs
    have hp := Nat.pos_of_ne_zero hne
    have ht := cut s hp r (mem_filter.mp hmem).2.le
    have hl := log_le_log (by positivity : (0:ℝ) < 2^(f s))
      (by exact_mod_cast Nat.pow_log_le_self 2 hne : (2:ℝ)^(f s) ≤ s)
    rw [log_pow] at hl
    have h₂ : 1/2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have hu : (f s:ℝ) ≤ 2*A*(r+1)*(1+log (r+1)) := by
      linarith [log_le_log (by positivity : (0:ℝ) < s)
        (by linarith [Nat.cast_nonneg (α := ℝ) s] : (s:ℝ) ≤ 2*s),
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (f s))]
    have hb : (r:ℝ)+1 ≤ 12800 * exp (r / 12800) := by
      linarith [add_one_le_exp ((r:ℝ)/12800)]
    have ha : 0 < A := by linarith
    refine hu.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*A))
      (le_trans (by linarith [log_le_sub_one_of_pos (by positivity : 0 < (r:ℝ)+1)] :
        1+log (r+1) ≤ (r:ℝ)+1) hb)
      (by linarith [log_nonneg (by simp : 1 ≤ (r:ℝ)+1)]) (by positivity)).trans_eq ?_)
    unfold C
    rw [show (r:ℝ)/6400 = r/12800+r/12800 by ring, exp_add]
    ring
  let J := range (⌊C * exp (r/6400)⌋₊ + 1)
  have hs : ∀ i ∈ T.erase 0, f i ∈ J :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hf i hi)))
  have hcard : ((T.erase 0).card:ℝ) ≤ J.card * (B * exp (r / 6400)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    have hr := sum_fiberwise_of_maps_to hs (fun _ => (1:ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at hr
    rw [← hr]
    refine sum_le_sum fun j _ => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hcount j r)
    intro s hs'
    obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs'
    obtain ⟨hne,hmem⟩ := mem_erase.mp hs₁
    rw [← hs₂]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self _ hne,
      Nat.lt_pow_succ_log_self (by decide) _⟩,(mem_filter.mp hmem).2.le⟩
  have hc : 0 ≤ C := by unfold C; nlinarith
  have hJ : (J.card:ℝ) ≤ (C+1)*exp (r/6400) := by
    unfold J
    rw [card_range, Nat.cast_succ]
    linarith [Nat.floor_le (show 0 ≤ C*exp (r/6400) by positivity),
      one_le_exp (show 0 ≤ (r:ℝ)/6400 by positivity)]
  have hz : (T.card:ℝ) ≤ (T.erase 0).card + (1:ℝ) := by
    exact_mod_cast (by rw [card_erase_eq_ite]; split <;> omega :
      T.card ≤ (T.erase 0).card + 1)
  have ht := hcard.trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  change (T.card:ℝ) ≤ _
  rw [show (r:ℝ)/3200 = r/6400+r/6400 by ring, exp_add]
  nlinarith [one_le_exp (show 0 ≤ (r:ℝ)/6400 by positivity)]

/-- Apply the translated estimate at the actual diameter within each band. -/
theorem WindowCount.sparse (hw : WindowCount) : SparseStarts := by
  obtain ⟨C,hC,h⟩ := hw.bound (by norm_num : (0:ℝ) < 1/6400)
  apply sparse_starts_of_bands
  refine ⟨C, by linarith, fun j r => ?_⟩
  rw [show (r:ℝ)/6400 = 1/6400*r by ring]
  apply h
  intro s hs d hd ht i hi
  have h₁ := mem_Ico.mp (mem_filter.mp hs).1
  have h₂ := mem_Ico.mp (mem_filter.mp ht).1
  have h₃ := mem_Ico.mp (mem_filter.mp hi).1
  rw [pow_succ] at h₂
  refine ⟨(horizon i).sqrt, ?_, (mem_filter.mp hi).2⟩
  have hu := log_le_log (by positivity : (0:ℝ) < d)
    (by exact_mod_cast (show d ≤ 2*i by omega) : (d:ℝ) ≤ 2*i)
  linarith [horizon_log (show 0 < i by omega)]

theorem SparseStarts.summable (h : SparseStarts) :
    Summable fun s => exp (-(minimumChanges s : ℝ) / 1600) := by
  obtain ⟨C,hC⟩ := h
  have hc : 0 ≤ C := by simpa using hC 0 0
  apply summable_of_sum_range_le (fun _ => (exp_pos _).le)
    (c := ∑' r : ℕ, C * exp (-(1/1600)/2)^r)
  intro N
  have hb := penalty_bound (by norm_num : (0:ℝ) < 1/1600) hc (range N) minimumChanges
    (fun r => by rw [show (1:ℝ)/1600/2*r = r/3200 by ring]; exact hC N r)
  simpa only [div_eq_mul_inv, one_mul, mul_comm (1600:ℝ)⁻¹, neg_mul] using hb

theorem summable_of_counts (hc : SparseStarts) (hp : Compression) :
    Summable fun s => charge s (horizon s) := by
  refine (hc.summable.mul_left (exp (100*π))).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hp] with s hs
  rw [Real.norm_of_nonneg (charge_nonneg ..), ← exp_add, neg_div, ← sub_eq_add_neg]
  exact charge_of_compression hs

end Erdos125

namespace Erdos125.Scan
open Finset Real Filter

/-! ## Sufficient growth of the number of available scales -/

section
open scoped Classical

def rounds (m : ℕ) := ⌈(m:ℝ)^(1-saving/2)⌉₊

private theorem scale_gain {A B ε : ℝ} (ha : 0 < A) (hb : 1 ≤ B) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      B * exp (8 + (16*(A*(m:ℝ)^(1-saving))+1)*log m) < (1+ε)^rounds m := by
  let K := log B + 10 + 16*A
  have hb' := log_nonneg hb
  have hk : 0 < K := by unfold K; positivity
  have hε := log_pos (show (1:ℝ) < 1+ε by linarith)
  have ht := isLittleO_log_rpow_atTop (half_pos saving_pos)
  have hu := ht.bound (show 0 < log (1+ε)/K by positivity)
  have hw := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,hw.eventually hu,
    (tendsto_log_atTop.comp hw).eventually (eventually_ge_atTop 1)] with m hm hu hl
  change 1 ≤ log m at hl
  have hp : (0:ℝ) < m := by positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let y := (m:ℝ)^(1-saving)
  have hy : 1 ≤ y := one_le_rpow hm' (by linarith [saving_le])
  rw [norm_of_nonneg (log_nonneg hm'),norm_of_nonneg (by positivity)] at hu
  have hu' := mul_le_mul_of_nonneg_left hu hk.le
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at hu'
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow]
  calc
    _ < K * log m * y := by
      have h₁ := one_le_mul_of_one_le_of_one_le hy hl
      have h₂ := le_mul_of_one_le_right (log_nonneg hm') hy
      unfold K
      change log B + (8+(16*(A*y)+1)*log m) < _
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₁ hb']
    _ ≤ _ := by
      have hy' : y*(m:ℝ)^(saving/2) ≤ rounds m := by
        unfold y
        rw [← rpow_add hp,show 1-saving+saving/2 = 1-saving/2 by ring]
        exact Nat.le_ceil _
      exact (mul_le_mul_of_nonneg_right hu' (zero_le_one.trans hy)).trans (by
        linarith only [mul_le_mul_of_nonneg_right hy' hε.le])

private theorem slack_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 0 < m →
      10^6*slack (2*m) ≤ B*(m:ℝ)^(1-saving) := by
  let C := (2+2*momentConstant)*2^(1-saving)
  have hc : 0 < C := by unfold C momentConstant distortion; positivity
  refine ⟨10^6*(98*π+4+C),by positivity,fun m hm => ?_⟩
  have hp : 1 ≤ (m:ℝ)^(1-saving) :=
    one_le_rpow (by exact_mod_cast hm) (by linarith [saving_le])
  have hh : powerCost (2*m) = C * (m:ℝ)^(1-saving) := by
    unfold C powerCost
    push_cast
    rw [mul_rpow (by norm_num) (by positivity),mul_assoc]
  rw [slack,hh]
  linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ 98*π+4) hp]

theorem scale_gain_of_selection {V ε : ℝ} (hv : 0 ≤ V) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type} [Fintype Ω] {x : Ω → ℝ} {U s l n R},
      Selected s l n V R x U → 1000000 ≤ R → n ≤ s → LongEnough s m →
      (110+5*V)*R < (1+ε)^rounds m*(1/(100*(V+1))) := by
  obtain ⟨B,hb,h⟩ := slack_bound
  let θ := 1/(10000*(V+1))
  have hθ : 0 < θ := by unfold θ; positivity
  let A := 5*B/θ^2
  have ha : 0 < A := by unfold A; positivity
  let D := (110+5*V)*100000*(100*(V+1))
  have hd : 1 ≤ D := by unfold D; nlinarith
  have ht := (tendsto_rpow_atTop saving_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by simp; omega) tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop (4*A)),
    scale_gain ha hd he,hz.eventually tilted_power] with m hm hu hg htilt
  intro Ω _ x U s l n R hf hr hn hl
  let y := (m:ℝ)^(1-saving)
  have hy : 0 < y := by unfold y; positivity
  have hp : 4*(A*y) < m := by
    unfold y
    rw [rpow_sub (by positivity),rpow_one,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    change 4*A < (m:ℝ)^saving at hu
    linarith only [mul_lt_mul_of_pos_right hu (by positivity : (0:ℝ) < m)]
  have h₁ : 10000*V*θ ≤ 1 := by
    unfold θ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h₂ : 5/θ ≤ θ/(B*y)*(A*y) := by unfold A; field_simp; exact le_rfl
  have hh := hf.size_control hr hn hm hl hp hθ h₁ (mul_pos hb hy) h₂ htilt (h m hm)
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)) ?_
  unfold D at hg
  linarith only [hg]

end

/-! ## Fitting the scales into a run without corrections -/

section
open scoped Classical

private theorem short_rounds {K : ℝ} (hk : 0 < K) :
    ∀ᶠ m : ℕ in atTop, (rounds m:ℝ)*log m ≤ saving/(4*K)*m := by
  have hp := saving_pos
  have ht := isLittleO_log_rpow_atTop (half_pos hp)
  have hu := ht.bound (show 0 < saving/(8*K) by positivity)
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hu]
    with m hm hu
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hy : 1 ≤ (m:ℝ)^(1-saving/2) := one_le_rpow hm' (by linarith [saving_le])
  rw [norm_of_nonneg (log_nonneg hm'),norm_of_nonneg (by positivity)] at hu
  have hd : (rounds m:ℝ) ≤ 2*(m:ℝ)^(1-saving/2) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  refine (mul_le_mul hd hu (log_nonneg hm') (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← rpow_add (by positivity : (0:ℝ) < m),sub_add_cancel,rpow_one]
  ring

def scaleFactor := 10^6*(1+logFactor)
def window (L : ℕ) := ⌈scaleFactor * log L⌉₊

theorem scaleFactor_pos : 0 < scaleFactor := by
  have := logFactor_pos
  unfold scaleFactor
  positivity

theorem window_tendsto : Tendsto window atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop scaleFactor_pos)

theorem window_fits :
    ∀ᶠ L : ℕ in atTop, let m := window L
      2*m^rounds m + 5 ≤ runLength L := by
  have hp := saving_pos
  have hk := scaleFactor_pos
  let K := scaleFactor+1
  have hk' : 0 < K := by unfold K; positivity
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (4*log 7/saving)),
    window_tendsto.eventually (eventually_gt_atTop 0),
    window_tendsto.eventually (short_rounds hk')] with L hl hz he hm hd
  intro m
  change 1 ≤ log L at hz
  change 4*log 7/saving ≤ log L at he
  change 0 < m at hm
  have h₁ : (m:ℝ) ≤ K*log L := by
    refine (Nat.ceil_lt_add_one (mul_nonneg hk.le (zero_le_one.trans hz))).le.trans ?_
    unfold K; linarith
  have h₂ := hd.trans (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ saving/(4*K) by positivity))
  rw [← mul_assoc,show saving/(4*K)*K = saving/4 by field_simp] at h₂
  have h₃ : 7*(m:ℝ)^rounds m ≤ (L:ℝ)^(saving/2) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_rpow (by positivity)]
    linarith only [h₂,(div_le_iff₀ hp).mp he]
  apply Nat.le_floor
  push_cast
  linarith [one_le_pow₀ (show (1:ℝ) ≤ m by exact_mod_cast hm) (n := rounds m)]

theorem window_long :
    ∀ᶠ s : ℕ in atTop, let m := window (horizon s)
      LongEnough s m ∧ jump s ≤ m := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,horizon_tendsto.eventually (eventually_ge_atTop 4),
    horizon_tendsto.eventually (ht.eventually (eventually_ge_atTop 1))] with s hs hl hz
  intro m
  let L := horizon s
  change 1 ≤ log L at hz
  have h₁ : (4:ℝ) ≤ L := by exact_mod_cast hl
  have h₂ : (L.sqrt:ℝ)+2 ≤ (L:ℝ)^2 := by
    nlinarith [Nat.cast_le (α := ℝ) |>.mpr (Nat.sqrt_le_self L)]
  have h₃ := log_le_log (by positivity) h₂
  rw [log_pow] at h₃
  push_cast at h₃
  have h₄ : 1 + log (2*s) ≤ 300 * log L := by linarith [horizon_log hs]
  have hp := logFactor_pos
  have h₅ := mul_le_mul_of_nonneg_left h₄ hp.le
  have h₆ : scaleFactor * log L ≤ (m:ℝ) := Nat.le_ceil _
  unfold scaleFactor at h₆
  have h₇ : 0 ≤ logFactor*log L := mul_nonneg hp.le (zero_le_one.trans hz)
  constructor
  · unfold LongEnough
    linarith only [h₅,h₆,h₇,hz]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 10*gapFactor s by linarith [gapFactor_ge hs])
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold jump buffer
  push_cast
  unfold gapFactor at hc ⊢
  linarith only [h₅,h₆,h₇,hz,hc]

end

/-! ## The aligned prefix count and entropy compression -/
open scoped Classical

theorem level_cost {M : ℝ} (hm : 1 ≤ M) :
    ∀ᶠ s : ℕ in atTop, ∀ n r : ℕ, n ≤ s → (minimumChanges s:ℝ) < 16*(r+1) →
      1000000 ≤ (r:ℝ) ∧ M*(level n+1) ≤ r := by
  obtain ⟨C,hC,h⟩ := start_cutoff
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp minimumChanges_tendsto
  have hp : Tendsto (fun s => (minimumChanges s:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun s => le_add_of_nonneg_right zero_le_one) ht
  have hm' : 0 < M := by linarith
  have hl := isLittleO_log_id_atTop.bound (show 0 < 1/(128*M) by positivity)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (10^8)),
    ht.eventually (eventually_ge_atTop (128*M*(2+log C))),hp.eventually hl]
    with s hs h₁ h₂ hl
  intro n r hn hr
  let p := (minimumChanges s:ℝ)
  change 10^8 ≤ p at h₁
  change 128*M*(2+log C) ≤ p at h₂
  change ‖log (p+1)‖ ≤ 1/(128*M)*‖p+1‖ at hl
  have hp' : 1 ≤ p+1 := by linarith
  have he : 0 < p+1 := by linarith
  rw [norm_of_nonneg (log_nonneg hp'),norm_of_nonneg he.le,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  have hc : 1 + log (n+1:ℝ) ≤ C*(p+1)^2 := by
    have h₃ := log_le_log (by positivity : 0 < (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ 2*s by exact_mod_cast (show n+1 ≤ 2*s by omega))
    refine (add_le_add le_rfl h₃).trans ((h s hs _ le_rfl).trans ?_)
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos he]) (by positivity)
  have h₃ := log_le_log (show 0 < 1 + log (n+1:ℝ) by
    linarith [log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)]) hc
  rw [log_mul (by positivity) (by positivity),log_pow] at h₃
  push_cast at h₃
  have h₄ : (level n:ℝ)+1 ≤ 2 + log C + 2*log (p+1) := by linarith [level_le n]
  change p < 16*(r+1) at hr
  constructor
  · linarith
  linarith only [mul_le_mul_of_nonneg_left h₄ hm'.le,h₁,h₂,hl,hr]

theorem aligned_bound (wc : WindowCount) :
    ∀ᶠ s : ℕ in atTop, let L := horizon s
      ∀ l n r : ℕ, n = l + runLength L → n ≤ L →
        (minimumChanges s : ℝ) < 16*(r+1) →
        ((prefixes s l n r).card : ℝ) ≤ exp (197/196*r) := by
  obtain ⟨H,C,hC,hb⟩ := budget wc (by norm_num : (0:ℝ) < 1/10^10)
  obtain ⟨ε,M,he,hm,ho⟩ := scale_obstruction wc (Nat.cast_nonneg (α := ℝ) H)
  have hc : 1 ≤ 10^7*C := by linarith
  filter_upwards [eventually_gt_atTop 0,level_cost hm,level_cost hc,window_long,
    horizon_tendsto.eventually window_fits,
    (window_tendsto.comp horizon_tendsto).eventually
      (scale_gain_of_selection (Nat.cast_nonneg (α := ℝ) H) he)]
    with s hs h₁ h₂ hw hf hg
  intro L l n r hn hL hr
  by_contra! ht
  have hns : n ≤ s := hL.trans ((depth_le (by omega : 0 < s/2+1)).trans (by omega))
  obtain ⟨hr',hm'⟩ := h₁ n r hns hr
  have hc' := (h₂ n r hns hr).2
  let d := rounds (window L)
  have hfit : 2*jump s^d + 5 ≤ runLength L :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left hw.2 d)) 5) hf
  obtain ⟨T,x,U,h⟩ := select hb (by omega : l < n) (r := r) (R := (r:ℝ)) rfl hr'
    (by linarith only [hc']) ht
  exact ho h hr' hm' hns (d := d) (by omega) (by omega) (hg h hr' hns hw.1)

end Erdos125.Scan

namespace Erdos125

theorem compression (wc : WindowCount) : Compression := by
  filter_upwards [Scan.aligned_bound wc, persistent_prefixes] with s hs hp
  intro h
  obtain ⟨l,n,r,he,hn,hr,hbig⟩ := hp h
  exact hbig.not_ge (hs l n r he hn hr)

end Erdos125
