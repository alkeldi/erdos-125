module

public import Solution.Windows
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # Counting short products of separated starts -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Covering low-change starts by shorter intervals

At each step keep one representative per cluster. Their cost in the
logarithm of the count is proportional to r² / log d. This quantity
at least doubles on the next, shorter interval. Stop as soon as log d
is comparable to r and use the logarithmic-depth count there.
-/

def starts (s d r : ℕ) :=
  (Icc s (s+d)).filter fun i => defect i (testDepth d) ≤ r

def ShortCount : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ,
      (((Icc s (s+d)).filter fun i => (defect i ⌈L*log d⌉₊:ℝ) ≤ M*log d).card : ℝ)
        ≤ exp (ε*log d)

def SpacedStarts (l : ℕ) (T : Finset ℕ) :=
  ∀ i ∈ T, ∀ j ∈ T, i < j → i+l < j

def SeparatedCount : Prop :=
  ∃ B H : ℝ, 0 < B ∧ 0 < H ∧ ∀ᶠ d : ℕ in atTop, ∀ s r : ℕ,
    log d ≤ 1600*r*log (log d) → H*r ≤ log d →
    ∀ T ⊆ starts s d r, SpacedStarts (testDepth d) T →
      (T.card:ℝ) ≤ exp (B*r^2/log d)

private theorem cluster_cover (l : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, SpacedStarts l T ∧ ∀ i ∈ S, ∃ t ∈ T, i ∈ Icc t (t+l) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨∅,by simp [h, SpacedStarts]⟩
    let a := S.min' h
    have ha : a ∈ S := min'_mem _ _
    obtain ⟨T,ht,hsep,hcov⟩ := ih (S.filter (a+l < ·)) (filter_ssubset.mpr ⟨a,ha,by omega⟩)
    have hb (i) (hi : i ∈ T) := (mem_filter.mp (ht hi)).2
    refine ⟨insert a T, insert_subset ha (ht.trans (filter_subset _ _)), ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
      · omega
      · exact hb _ hj
      · have := hb _ hi; omega
      · exact hsep i hi j hj hij
    intro i hi
    by_cases hle : i ≤ a+l
    · exact ⟨a,mem_insert_self ..,mem_Icc.mpr ⟨min'_le _ _ hi,hle⟩⟩
    obtain ⟨t,ht,ht'⟩ := hcov i (mem_filter.mpr ⟨hi,lt_of_not_ge hle⟩)
    exact ⟨t,mem_insert_of_mem ht,ht'⟩

private theorem cover_bound {d s r : ℕ} {A G : ℝ}
    (hl : testDepth d ≤ d) (hg : 0 ≤ G)
    (hsep : ∀ T ⊆ starts s d r, SpacedStarts (testDepth d) T → (T.card:ℝ) ≤ A)
    (hsub : ∀ t, ((starts t (testDepth d) r).card:ℝ) ≤ G) :
    ((starts s d r).card:ℝ) ≤ A * G := by
  obtain ⟨T,hT,hsp,hcov⟩ := cluster_cover (testDepth d) (starts s d r)
  have hmono : testDepth (testDepth d) ≤ testDepth d :=
    Nat.floor_mono (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hl) (by norm_num))
  have hs : starts s d r ⊆ T.biUnion (fun t => starts t (testDepth d) r) := by
    intro i hi
    obtain ⟨t,ht,hm⟩ := hcov i hi
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm,(defect_mono i hmono).trans (mem_filter.mp hi).2⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun i _ => hsub i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hsep T hT hsp) hg

private theorem short_fits {L : ℝ} (hL : 0 < L) :
    ∀ᶠ d : ℕ in atTop, ⌈L*log d⌉₊ ≤ testDepth d := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).bound
    (show 0 < (L+1)⁻¹ by positivity)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually hl,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with d h hd
  change 1 ≤ log d at hd
  change ‖log d‖ ≤ (L+1)⁻¹ * ‖(d:ℝ)^(1/200:ℝ)‖ at h
  rw [norm_of_nonneg (by linarith : 0 ≤ log d),norm_of_nonneg (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity)] at h
  have hb := Nat.ceil_lt_add_one (mul_nonneg hL.le (log_natCast_nonneg d))
  exact Nat.le_floor (by linarith)

theorem ShortCount.terminal (hc : ShortCount) {H ε : ℝ} (hH : 0 < H) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ s r : ℕ, log d ≤ H*r →
      ((starts s d r).card:ℝ) ≤ exp (ε/2*r) := by
  obtain ⟨L,hL,h⟩ := hc (4/ε) (ε/(2*H)) (by positivity) (by positivity)
  filter_upwards [h,short_fits hL,eventually_ge_atTop 2] with d hc' hfit hd
  intro s r hr
  by_cases hsmall : (r:ℝ) ≤ 4/ε*log d
  · refine le_trans ?_ ((hc' s).trans (exp_le_exp.mpr ?_))
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,(Nat.cast_le.mpr ((defect_mono i hfit).trans hf)).trans hsmall⟩
    · exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ ε/(2*H))).trans_eq
        (by field_simp)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hu : ((starts s d r).card:ℝ) ≤ (d:ℝ)^2 := by
    have h := card_filter_le (Icc s (s+d)) (fun i => defect i (testDepth d) ≤ r)
    rw [Nat.card_Icc] at h
    have h' : ((starts s d r).card:ℝ) ≤ d+1 := by
      exact_mod_cast (show (starts s d r).card ≤ d+1 by unfold starts; omega)
    nlinarith
  refine hu.trans ((log_le_iff_le_exp (by positivity)).mp ?_)
  rw [log_pow]
  rw [div_mul_eq_mul_div] at hsmall
  push_cast
  linarith [(div_lt_iff₀ he).mp (not_le.mp hsmall)]

/-- Above the two-start threshold the square-root error in a separated
count is bounded by r² / log d. -/
theorem threshold_size (R : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ r : ℕ, log d ≤ 1600*r*log (log d) →
      R ≤ r ∧ √(log d) ≤ (r:ℝ)^2 / log d := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
    (by norm_num : (0:ℝ) < 1/1600)
  have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp ht
  filter_upwards [ht.eventually hz,hu.eventually_ge_atTop R,ht.eventually_ge_atTop 2] with d h hR hd
  let z := log d
  change 2 ≤ z at hd
  have hp : 0 < z := by linarith
  change ‖log z‖ ≤ 1/1600 * ‖z^(1/4:ℝ)‖ at h
  change R ≤ z^(3/4:ℝ) at hR
  rw [norm_of_nonneg (log_nonneg (by linarith)),norm_of_nonneg (by positivity)] at h
  intro r hr
  have hlow : z^(3/4:ℝ) ≤ r := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (1/4))
    rw [← rpow_add hp,show (3:ℝ)/4+1/4 = 1 by norm_num,rpow_one]
    change z ≤ 1600*r*log z at hr
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]
  refine ⟨hR.trans hlow,(le_div_iff₀ hp).mpr ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlow 2)
  change √z * z ≤ _
  rw [sqrt_eq_rpow, ← rpow_mul_natCast (by positivity), ← rpow_add_one hp.ne']
  norm_num

private theorem threshold_down {x y r : ℝ} (hy : exp 1 ≤ y) (hyx : y ≤ x) (hr : 0 ≤ r)
    (hx : x ≤ 1600*r*log x) : y ≤ 1600*r*log y := by
  have hp := (exp_pos _).trans_le hy
  have hm := log_div_self_antitoneOn hy (hy.trans hyx) hyx
  have h₁ : 1 ≤ 1600*r*(log x/x) := by
    rw [← mul_div_assoc, le_div_iff₀ (hp.trans_le hyx), one_mul]
    exact hx
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1600*r))
  rwa [← mul_div_assoc, le_div_iff₀ hp, one_mul] at h₂

private theorem shrink {d : ℕ} (hk : 400 ≤ log d) :
    log d / 400 ≤ log (testDepth d) ∧ 2 * log (testDepth d) ≤ log d ∧ testDepth d < d := by
  have hd : 0 < d := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hk
  have hp : 0 < (d:ℝ) := by positivity
  have hh : 1 ≤ testDepth d :=
    Nat.le_floor (by push_cast; exact one_le_rpow (by exact_mod_cast hd) (by norm_num))
  have ht : (1:ℝ) ≤ testDepth d := by exact_mod_cast hh
  have hl : 0 < (testDepth d:ℝ) := by linarith
  have hx := log_le_log hl (Nat.floor_le (by positivity : 0 ≤ (d:ℝ)^(1/200:ℝ)))
  have hy := log_le_log (by positivity : 0 < (d:ℝ)^(1/200:ℝ))
    (show (d:ℝ)^(1/200:ℝ) ≤ 2*testDepth d by
      unfold testDepth at *; linarith [Nat.lt_floor_add_one ((d:ℝ)^(1/200:ℝ))])
  rw [log_rpow hp] at hx hy
  rw [log_mul (by norm_num) hl.ne'] at hy
  exact ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)],by linarith,
    Nat.cast_lt.mp ((log_lt_log_iff hl hp).mp (by linarith))⟩

theorem window_count (hshort : ShortCount) (hsep : SeparatedCount) : WindowCount := by
  obtain ⟨B,H₀,hB,hH₀,hsep⟩ := hsep
  intro ε hε
  let H := max H₀ (4*B/ε)
  have hh : H₀ ≤ H := le_max_left ..
  have hH := hH₀.trans_le hh
  have hcost := (div_le_iff₀ hε).mp (show 4*B/ε ≤ H from le_max_right ..)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (hsep.and (hshort.terminal hH hε)))
  let Z := 400 + log D + exp 1
  have hZ : 400 ≤ Z := by unfold Z; linarith [log_natCast_nonneg D, exp_pos 1]
  filter_upwards [ht.eventually_ge_atTop Z,threshold_size (400*Z/H)] with d hd hsize
  intro s r hr
  have hlarge := (div_le_iff₀ hH).mp (hsize r hr).1
  have result (m : ℕ) (hm : Z ≤ log m) (htop : log m ≤ 1600*r*log (log m)) (u : ℕ) :
      ((starts u m r).card:ℝ) ≤ exp (ε/2*r) ∨
      ((starts u m r).card:ℝ) ≤ exp (ε*r - B*r^2/log m) := by
    induction m using Nat.strong_induction_on generalizing u with
    | ind m ih =>
      have hm' := hZ.trans hm
      have hlog : 0 < log m := by linarith
      have hpos : 0 < (m:ℝ) := by
        by_contra! h
        rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hlog
        exact lt_irrefl _ hlog
      have hDm : D ≤ m := Nat.cast_le.mp ((log_le_log_iff
        (Nat.cast_pos.mpr (hD D le_rfl).1) hpos).mp (by unfold Z at hm; linarith [exp_pos 1]))
      obtain ⟨_,h₁,h₂⟩ := hD m hDm
      rcases le_total (log m) (H*r) with h | h
      · exact Or.inl (h₂ u r h)
      right
      obtain ⟨hlo,hhi,hlt⟩ := shrink hm'
      have hz : Z ≤ log (testDepth m) := by linarith
      have hy : exp 1 ≤ log (testDepth m) := by unfold Z at hz; linarith [log_natCast_nonneg D]
      have hsmall := threshold_down hy (by linarith) (Nat.cast_nonneg _) htop
      let c := B*r^2/log m
      have hc : 4*c ≤ ε*r := by
        unfold c
        rw [← mul_div_assoc, div_le_iff₀ hlog]
        linarith only [mul_le_mul_of_nonneg_right hcost (sq_nonneg (r:ℝ)),
          mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ε*r)]
      have sub (t) : ((starts t (testDepth m) r).card:ℝ) ≤ exp (ε*r - 2*c) := by
        rcases ih _ hlt hz hsmall t with h'|h'
        · exact h'.trans (exp_le_exp.mpr (by linarith))
        refine h'.trans (exp_le_exp.mpr (sub_le_sub_left ?_ _))
        unfold c
        rw [← mul_div_assoc, div_le_div_iff₀ hlog ((exp_pos _).trans_le hy)]
        linarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ B*r^2)]
      have hu := (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)).trans h
      refine (cover_bound hlt.le (exp_pos _).le (h₁ u r htop hu) sub).trans_eq ?_
      rw [← exp_add]
      unfold c
      congr 1
      ring
  change Z ≤ log d at hd
  rcases result d hd hr s with h|h
  · exact h.trans (exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
  exact h.trans (exp_le_exp.mpr (sub_le_self _ (div_nonneg (by positivity) (log_natCast_nonneg d))))

/-! ## Product growth from integer coordinates

Products of h orbit slopes in an interval of length d have at most
(hd+1)² labels. On the other hand, if the slopes admit small integer
vectors that add under these identities, each label has few preimages.
-/

section
open scoped Classical

variable {ι : Type*} [Fintype ι] {S : Finset ℕ} {h s d W : ℕ}

def boxSize (v : ι → ℤ) := ∏ j, ((v j).natAbs + 1)

def Preserves (S : Finset ℕ) (h : ℕ) (v : ℕ → ι → ℤ) :=
  ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
    (∏ j, ratio (f j)) = ∏ j, ratio (g j) →
    ∀ k, ∑ j, v (f j) k = ∑ j, v (g j) k

private def signs (v : ι → ℤ) :=
  Fintype.piFinset fun j => if v j = 0 then univ else {decide (0 < v j)}

private theorem sign_cover (v : ι → ℤ) :
    Fintype.card (ι → Bool) ≤ (signs v).card * boxSize v := by
  rw [signs, Fintype.card_piFinset,boxSize,← prod_mul_distrib]
  rw [Fintype.card_fun,Fintype.card_bool,← card_univ,← prod_const]
  apply Finset.prod_le_prod
  intro j _
  split
  · simp
  · rw [card_singleton,one_mul]; omega

private theorem choose_signs (v : ℕ → ι → ℤ) (hw : ∀ i ∈ S, boxSize (v i) ≤ W) :
    ∃ T ⊆ S, S.card ≤ T.card * W ∧
      ∃ σ : ι → Bool, ∀ i ∈ T, ∀ j, (↑(v i j).natAbs : ℤ) =
        if σ j then v i j else -v i j := by
  let F (σ : ι → Bool) := S.filter fun i => σ ∈ signs (v i)
  obtain ⟨σ,_,hσ⟩ := exists_max_image univ (fun τ => (F τ).card) univ_nonempty
  refine ⟨F σ,filter_subset _ _,?_,σ,?_⟩
  · have count : ∑ i ∈ S, (signs (v i)).card = ∑ τ, (F τ).card := by
      simp only [F,card_filter]
      rw [sum_comm]
      simp
    apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := ι → Bool))
    calc
      _ = ∑ _i ∈ S, Fintype.card (ι → Bool) := by simp
      _ ≤ ∑ i ∈ S, (signs (v i)).card * W :=
        sum_le_sum fun i hi => (sign_cover _).trans (Nat.mul_le_mul_left _ (hw i hi))
      _ ≤ (∑ _τ : ι → Bool, (F σ).card) * W := by
        rw [← sum_mul,count]
        exact Nat.mul_le_mul_right _ (sum_le_sum hσ)
      _ = _ := by simp; ring
  intro i hi j
  have hj := Fintype.mem_piFinset.mp (mem_filter.mp hi).2 j
  by_cases hz : v i j = 0
  · simp [hz]
  simp only [ite_eq_right hz, mem_singleton] at hj
  rw [hj]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

private theorem succ_sum_le_prod {α : Type*} (I : Finset α) (f : α → ℕ) :
    (∑ i ∈ I, f i) + 1 ≤ ∏ i ∈ I, (f i + 1) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,prod_insert hi]
    nlinarith [Nat.zero_le (f i * ∑ j ∈ I, f j)]

private theorem label_count {T : Finset ℕ} (ht : T ⊆ Icc s (s+d))
    (v : ℕ → ι → ℤ) (hi : Set.InjOn v T) (hw : ∀ i ∈ T, boxSize (v i) ≤ W)
    (hpres : Preserves T h v) (σ : ι → Bool)
    (hs : ∀ i ∈ T, ∀ j, (↑(v i j).natAbs : ℤ) = if σ j then v i j else -v i j) :
    T.card ^ h ≤ (W^h)^h * (h*d+1)^2 := by
  let P := Fintype.piFinset (fun _ : Fin h => T)
  let label (f : Fin h → ℕ) := (∑ j, (f j-s), ∑ j, (width (f j)-width s))
  let Q := range (h*d+1) ×ˢ range (h*d+1)
  have lab (f) (hf : f ∈ P) : label f ∈ Q := by
    have bound (g : Fin h → ℕ) (hb : ∀ j, g j ≤ d) :
        (∑ j, g j) ∈ range (h*d+1) := mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using sum_le_sum (s := univ) (fun i _ => hb i)))
    have hm (j) := mem_Icc.mp (ht (Fintype.mem_piFinset.mp hf j))
    exact mem_product.mpr ⟨bound _ (fun j => by have := hm j; omega),
      bound _ (fun j => (width_sub (hm j).1).trans (by have := hm j; omega))⟩
  have eq (f g) (hf : f ∈ P) (hg : g ∈ P) (he : label f = label g) :
      ∀ k, ∑ j, (v (f j) k).natAbs = ∑ j, (v (g j) k).natAbs := by
    have norm (a : ℕ → ℕ) (ha : Monotone a) (p) (hp : p ∈ P) :
        ∑ j, a (p j) = (∑ j, (a (p j) - a s)) + ∑ _j : Fin h, a s := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => (Nat.sub_add_cancel
        (ha (mem_Icc.mp (ht (Fintype.mem_piFinset.mp hp j))).1)).symm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hw' : Monotone width := fun _ _ l =>
      Nat.log_mono_right (Nat.pow_le_pow_right (by decide) l)
    have heq : (∏ j, ratio (f j)) = ∏ j, ratio (g j) := by
      simp only [ratio,prod_div_distrib,prod_pow_eq_pow_sum]
      rw [norm width hw' f hf, norm width hw' g hg, h₂]
      have hh := norm id monotone_id f hf
      have hh' := norm id monotone_id g hg
      simp only [id_eq] at hh hh'
      rw [hh,hh',h₁]
    intro k
    have hv := hpres _ _ (Fintype.mem_piFinset.mp hf) (Fintype.mem_piFinset.mp hg) heq k
    have hor (p) (hp : p ∈ P) : (↑(∑ j, (v (p j) k).natAbs) : ℤ) =
        if σ k then ∑ j, v (p j) k else -(∑ j, v (p j) k) := by
      rw [Nat.cast_sum]
      simp_rw [fun j => hs _ (Fintype.mem_piFinset.mp hp j) k]
      split <;> simp_all only [sum_neg_distrib]
    exact Nat.cast_injective (R := ℤ) (by rw [hor f hf, hor g hg, hv])
  have bound (q) (_ : q ∈ Q) : (P.filter fun f => label f = q).card ≤ (W^h)^h := by
    let R := P.filter fun f => label f = q
    rcases R.eq_empty_or_nonempty with hr|hr
    · change R.card ≤ _; simp [hr]
    obtain ⟨g,hg⟩ := hr
    obtain ⟨hgp,he⟩ := mem_filter.mp hg
    let V := Fintype.piFinset (fun k => range ((∑ j, (v (g j) k).natAbs)+1))
    have hV : V.card ≤ W^h := by
      rw [Fintype.card_piFinset]
      simp only [card_range]
      refine (Finset.prod_le_prod fun k _ => succ_sum_le_prod _ _).trans ?_
      rw [Finset.prod_comm]
      simpa [boxSize] using Finset.prod_le_prod (s := univ)
        (fun j _ => hw _ (Fintype.mem_piFinset.mp hgp j))
    let b (i : ℕ) (k : ι) := (v i k).natAbs
    have hb : Set.InjOn b T := by
      intro i hi' j hj' hij
      apply hi hi' hj'
      funext k
      have hk := congrArg (Nat.cast : ℕ → ℤ) (congrFun hij k)
      unfold b at hk
      rw [hs _ hi' k,hs _ hj' k] at hk
      split at hk <;> omega
    have maps : Set.MapsTo (fun f : Fin h → ℕ => b ∘ f) ↑R
        ↑(Fintype.piFinset (fun _ : Fin h => V)) := by
      intro f hf
      obtain ⟨hf,he'⟩ := mem_filter.mp hf
      refine Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mpr fun k => ?_
      rw [mem_range,← eq f g hf hgp (he'.trans he.symm)]
      exact Nat.lt_succ_of_le (single_le_sum (f := fun i => (v (f i) k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j))
    refine (card_le_card_of_injOn _ maps ?_).trans ?_
    · intro f hf g hg e
      exact funext fun j => hb (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 j)
        (Fintype.mem_piFinset.mp (mem_filter.mp hg).1 j) (congrFun e j)
    · simpa [Fintype.card_piFinset] using Nat.pow_le_pow_left hV h
  simpa [P,Q,Fintype.card_piFinset,sq] using card_le_mul_card_image_of_maps_to lab _ bound

theorem product_bound {v : ℕ → ι → ℤ} (hS : S ⊆ Icc s (s+d)) (hi : Set.InjOn v S)
    (hw : ∀ i ∈ S, boxSize (v i) ≤ W) (hr : Preserves S h v) :
    S.card ^ h ≤ (h*d+1)^2 * W^(h*h+h) := by
  obtain ⟨T,ht,hc,σ,hs⟩ := choose_signs _ hw
  have hh : Preserves T h v :=
    fun _ _ hf hg => hr _ _ (fun j => ht (hf j)) (fun j => ht (hg j))
  have hb := label_count (ht.trans hS) v (hi.mono (by exact ht))
    (fun i h => hw i (ht h)) hh σ hs
  refine (Nat.pow_le_pow_left hc h).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ hb).trans_eq (by rw [pow_add,pow_mul]; ring)

/-- It suffices to encode a fraction exp(-L) of the starts, with
at most exp(B) choices for a coordinatewise divisor of each vector. -/
def Encoded (S : Finset ℕ) (h : ℕ) (L B : ℝ) :=
  ∃ T ⊆ S, (S.card:ℝ) ≤ T.card * exp L ∧
    ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v T ∧
      (∀ i ∈ T, (boxSize (v i):ℝ) ≤ exp B) ∧ Preserves T h v

theorem Encoded.bound {L B : ℝ} (hc : Encoded S h L B)
    (hs : S ⊆ Icc s (s+d)) (hd : 2 ≤ d) (hh : 0 < h) (hu : h ≤ d) :
    (S.card:ℝ) ≤ exp (6*log d/h + (h+1)*B + L) := by
  obtain ⟨T,ht,hl,k,v,hi,hw,he⟩ := hc
  have hg := product_bound (ht.trans hs) hi (fun i h => Nat.le_floor (hw i h)) he
  have hp : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hm : ((h*d+1:ℕ):ℝ) ≤ (d:ℝ)^3 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right hp (sq_nonneg (d:ℝ))]
  rw [exp_add]
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  apply le_of_pow_le_pow_left₀ hh.ne' (exp_pos _).le
  rw [← exp_natCast_mul, mul_add, mul_div_cancel₀ _ (by positivity : (h:ℝ) ≠ 0),
    exp_add, show (6:ℝ) = ↑(3*2:ℕ) by norm_num, ← log_pow, exp_log (by positivity), pow_mul]
  have hg' := Nat.cast_le (α := ℝ) |>.mpr hg
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hg'
  refine hg'.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) ?_
    (by positivity) (by positivity))
  refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos B).le) _).trans_eq ?_
  rw [← exp_natCast_mul]
  push_cast
  congr 1
  ring

end

/-! ## The product length for separated starts -/

def copies (d r : ℕ) := ⌈(log d/r)^2⌉₊

theorem copies_bounds :
    ∀ᶠ d : ℕ in atTop, ∀ r : ℕ, log d ≤ 1600*r*log (log d) →
      0 < r ∧ 0 < copies d r ∧ copies d r ≤ d ∧
      (copies d r:ℝ) ≤ (log d)^(1/4:ℝ) ∧
      log d / copies d r ≤ (r:ℝ)^2 / log d := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).bound
    (by norm_num : (0:ℝ) < 1/3200)
  filter_upwards [ht.eventually ha,ht.eventually_ge_atTop 256] with d hb hd
  intro r hr
  let z := log d
  change 256 ≤ z at hd
  change ‖log z‖ ≤ (1:ℝ)/3200 * ‖z^(1/8:ℝ)‖ at hb
  change z ≤ 1600*r*log z at hr
  have hp : 0 < z := by linarith
  have hr' : 0 < r := Nat.pos_of_ne_zero fun e => by simp [e] at hr; linarith
  have hq : 0 < z/r := by positivity
  have ht' : 0 < copies d r := Nat.ceil_pos.mpr (pow_pos hq _)
  rw [norm_of_nonneg (log_nonneg (by linarith)),norm_of_nonneg (by positivity)] at hb
  have hu : z/r ≤ z^(1/8:ℝ)/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (r:ℝ))]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) r)]
  have hv : (copies d r:ℝ) ≤ z^(1/4:ℝ) := by
    have h := pow_le_pow_left₀ hq.le hu 2
    conv_rhs at h => rw [div_pow,← rpow_mul_natCast hp.le,show (1/8:ℝ)*↑(2:ℕ) = 1/4 by norm_num]
    have ht : 4 ≤ z^(1/4:ℝ) := by
      rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0:ℝ) < 4),
        ← rpow_mul hp.le]
      norm_num
      exact hd
    unfold copies
    change (⌈(z/r)^2⌉₊:ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one (sq_nonneg (z/r))]
  refine ⟨hr',ht',Nat.cast_le (α := ℝ) |>.mp (hv.trans ?_),hv,?_⟩
  · refine (rpow_le_self_of_one_le (by linarith) (by norm_num)).trans ?_
    exact log_le_self (Nat.cast_nonneg _)
  have hh : (z/r)^2 ≤ (copies d r:ℝ) := Nat.le_ceil _
  rw [div_pow,div_le_iff₀ (by positivity)] at hh
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith

def SeparatedEncoding : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ d : ℕ in atTop, ∀ s r : ℕ,
    log d ≤ 1600*r*log (log d) → H*r ≤ log d →
    ∀ T ⊆ starts s d r, SpacedStarts (testDepth d) T →
      Encoded T (copies d r) (√(log d)) (2*(log d)^(1/4:ℝ))

theorem SeparatedEncoding.count (he : SeparatedEncoding) : SeparatedCount := by
  obtain ⟨H,hH,h⟩ := he
  refine ⟨11,H,by norm_num,hH,?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,copies_bounds,threshold_size 0,eventually_ge_atTop 2,
    ht.eventually_ge_atTop 1] with d hd hc hs hd' hl
  change 1 ≤ log d at hl
  intro s r hr ht T hT hsep
  obtain ⟨_,hh,hu,hc',hb⟩ := hc r hr
  refine ((hd s r hr ht T hT hsep).bound (hT.trans (filter_subset _ _)) hd' hh hu).trans
    (exp_le_exp.mpr ?_)
  have hm := mul_le_mul_of_nonneg_right
    (add_le_add hc' (one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4)))
    (by positivity : 0 ≤ (log d)^(1/4:ℝ))
  have hq : (log d)^(1/4:ℝ) * (log d)^(1/4:ℝ) = √(log d) := by
    rw [← rpow_add (by linarith : 0 < log d),sqrt_eq_rpow]
    norm_num
  rw [add_mul,add_mul,hq] at hm
  rw [mul_div_assoc,mul_div_assoc]
  linarith [(hs r hr).2]

end Erdos125
