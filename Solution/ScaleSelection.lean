module

public import Solution.FrozenDigits
public import Solution.NumberFields

/-! # Selecting a common scale -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Fitting the quiet interval and the coefficient budget

Write z = log d. Scan K consecutive powers of two. For a chosen m,
the sparse interval ends at Qm, and the quiet interval at 2^t Qm.
-/

structure Schedule (d r h : ℕ) (P : ℝ) where
  K : ℕ
  q : ℕ
  t : ℕ
  R : ℕ
  pos : 1 ≤ K
  few : 4*q*r ≤ K*(R+1)
  none : 4*t*r ≤ K
  gap : 100*h ≤ 2^t
  depth : 2 * 2^(K+(K+q+t)) ≤ testDepth d
  start : log d ≤ (2:ℝ)^K
  length : (log d)^4 ≤ (2:ℝ)^q
  bins : (2:ℝ)^q ≤ exp (log d)
  room : P*(2*((R:ℝ)+1)+2)*log (P*h) ≤ log (log d)
  loss : 2*((R:ℝ)+2)*((2:ℝ)^q)^(R+1) ≤ exp (√(log d))

private theorem length_budget {P : ℝ} (hp : 100 ≤ P) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ d r : ℕ, 0 < r → H*r ≤ log d →
      10^7*P*log (P*copies d r) ≤ log d/r := by
  have hp' : 0 < P := by linarith
  let c := (10^7*P)⁻¹/4
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨H,hH⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.bound hc).and (eventually_ge_atTop (max 1 (log (2*P)/c))))
  refine ⟨max 1 H,le_max_left _ _,fun d r hr h => ?_⟩
  let x := log d / r
  have hx : max 1 H ≤ x := (le_div_iff₀ (by positivity : 0 < (r:ℝ))).mpr h
  obtain ⟨h₁,h₂⟩ := hH x ((le_max_right ..).trans hx)
  have hx' := (le_max_left ..).trans h₂
  have h₃ := (div_le_iff₀ hc).mp ((le_max_right ..).trans h₂)
  rw [norm_of_nonneg (log_nonneg hx'),id_eq,norm_of_nonneg (by linarith : 0 ≤ x)] at h₁
  have hb : (copies d r:ℝ) ≤ 2*x^2 := by
    refine (Nat.ceil_lt_add_one (sq_nonneg x)).le.trans ?_
    nlinarith
  have hpos : 0 < (copies d r:ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (show 0 < x^2 by nlinarith))
  have hl := log_le_log (mul_pos hp' hpos) (mul_le_mul_of_nonneg_left hb hp'.le)
  conv_rhs at hl => rw [show P*(2*x^2) = (2*P)*x^2 by ring,log_mul (by positivity) (by positivity),log_pow]
  push_cast at hl
  have h₄ : log (P*copies d r) ≤ 4*c*x := by linarith [mul_nonneg hc.le (show 0 ≤ x by linarith)]
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 10^7*P)).trans_eq ?_
  change _ = x
  unfold c
  field_simp

private theorem choices {P z : ℝ} {r h : ℕ} (hp : 100 ≤ P) (hr : 0 < r) (hh : 0 < h)
    (hz : 1 ≤ log z) (hr' : z ≤ 1600*r*log z) (hc : 10^7*P*log (P*h) ≤ z/r)
    (hz' : 50000 * log z ≤ z) :
    ∃ K q t R : ℕ, 1 ≤ K ∧ 4*q*r ≤ K*(R+1) ∧ 4*t*r ≤ K ∧
      100*h ≤ 2^t ∧ ((K:ℝ)+ (K+q+t) + 1) ≤ z/200 ∧ z ≤ (2:ℝ)^K ∧
      z^4 ≤ (2:ℝ)^q ∧ (2:ℝ)^q ≤ exp z ∧
      P*(2*((R:ℝ)+1)+2)*log (P*h) ≤ log z ∧ R+1 ≤ log z ∧ (q:ℝ) ≤ 11*log z := by
  let w := log (P*h)
  have hp' : 0 < P := by linarith
  have hph : 100*h ≤ P*(h:ℝ) := mul_le_mul_of_nonneg_right hp (by positivity)
  have hw : 1 ≤ w := by
    have h₀ : (1:ℝ) ≤ h := by exact_mod_cast hh
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_d9])
  have hw' : 0 < w := by linarith
  have h₁ : 10^7*P*w*r ≤ z := (le_div_iff₀ (by positivity : 0 < (r:ℝ))).mp hc
  have h₂ : 10*P*w ≤ log z := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (by linarith : 0 ≤ log z)]
  let K := ⌊z/2000⌋₊
  let q := ⌈10*log z⌉₊
  let t := ⌈2*w⌉₊
  let R := ⌊log z / (10*P*w)⌋₊
  have hk : z/4000 ≤ K := by unfold K; linarith [Nat.lt_floor_add_one (z/2000)]
  have hk' : (K:ℝ) ≤ z/2000 := Nat.floor_le (by linarith)
  have hq : (q:ℝ) ≤ 11*log z :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 10*log z)).le.trans (by linarith)
  have ht : (t:ℝ) ≤ 3*w :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*w)).le.trans (by linarith)
  have hR := (div_lt_iff₀ (by positivity : 0 < 10*P*w)).mp (Nat.lt_floor_add_one (log z/(10*P*w)))
  have hR' : (R:ℝ)*(10*P*w) ≤ log z := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by exact div_nonneg (by linarith) (by positivity)))
  have hlog : 1/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hz₀ : 0 < z := by linarith
  refine ⟨K,q,t,R,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hq⟩
  · exact_mod_cast (show (1:ℝ) ≤ K by linarith)
  · suffices (4:ℝ)*q*r ≤ K*((R:ℝ)+1) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 10*P*w)
    refine le_trans ?_ (show (K:ℝ)*log z ≤ K*((R:ℝ)+1)*(10*P*w) by
      rw [mul_assoc (K:ℝ)]
      exact mul_le_mul_of_nonneg_left hR.le (by positivity))
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) q)
    have h₄ := mul_le_mul_of_nonneg_right hq hz₀.le
    have h₅ := mul_le_mul_of_nonneg_right hk (show 0 ≤ log z by linarith)
    linarith only [h₃,h₄,h₅,mul_pos hz₀ (by linarith : 0 < log z)]
  · have h₃ : (4:ℝ)*t*r ≤ K := by
      have h₄ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) r)
      have h₅ := mul_le_mul_of_nonneg_right hp (show 0 ≤ w*r by positivity)
      linarith only [h₁,h₄,h₅,hk,show 0 ≤ w*r by positivity]
    exact_mod_cast h₃
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    apply hph.trans
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    change w ≤ _
    linarith only [show 2*w ≤ t from Nat.le_ceil _,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) t)]
  · nlinarith only [hp,hw,h₂,hk',hq,ht,hz,hz']
  · rw [← log_le_log_iff hz₀ (by positivity),log_pow]
    linarith only [hz',hk,hz,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) K)]
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [hz,show 10*log z ≤ q from Nat.le_ceil _,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) q)]
  · rw [← log_le_iff_le_exp (by positivity),log_pow]
    linarith only [hz,hz',hq,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) q) hlog']
  · change P*_ * w ≤ _
    linarith
  · nlinarith only [hp,hw,h₂,hR',mul_le_mul_of_nonneg_left (show 100 ≤ P*w by nlinarith only [hp,hw])
      (Nat.cast_nonneg (α := ℝ) R)]

private theorem parameters :
    ∀ᶠ d : ℕ in atTop, 1 ≤ log (log d) ∧ 50000 * log (log d) ≤ log d ∧
      15 * (log (log d))^2 ≤ √(log d) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha := isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/50000)
  have hb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ht.eventually_ge_atTop 1,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually ha,ht.eventually hb] with d hd hl h₁ h₂
  let z := log d
  change 1 ≤ z at hd
  change 1 ≤ log z at hl
  change ‖log z‖ ≤ (1:ℝ)/50000 * ‖z‖ at h₁
  change ‖log z‖ ≤ (1:ℝ)/4 * ‖z^(1/4:ℝ)‖ at h₂
  rw [norm_of_nonneg (by linarith : 0 ≤ log z),norm_of_nonneg (by linarith : 0 ≤ z)] at h₁
  rw [norm_of_nonneg (by linarith : 0 ≤ log z),norm_of_nonneg (by positivity)] at h₂
  refine ⟨hl,show 50000*log z ≤ z by linarith,?_⟩
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ log z) h₂ 2
  rw [mul_pow,← rpow_mul_natCast (by linarith : 0 ≤ z),
    show (1/4:ℝ)*↑(2:ℕ) = 1/2 by norm_num,← sqrt_eq_rpow] at h₃
  change 15*(log z)^2 ≤ √z
  linarith [sq_nonneg (log z)]

theorem schedules {P : ℝ} (hp : 100 ≤ P) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ d : ℕ in atTop, ∀ r : ℕ,
      log d ≤ 1600*r*log (log d) → H*r ≤ log d →
      Nonempty (Schedule d r (copies d r) P) := by
  obtain ⟨H,hH,h⟩ := length_budget hp
  refine ⟨H,by linarith,?_⟩
  filter_upwards [parameters,copies_bounds,eventually_ge_atTop 1] with d hd hc hd'
  intro r hr he
  obtain ⟨hr',hh,_⟩ := hc r hr
  obtain ⟨hl,hz,hz'⟩ := hd
  obtain ⟨K,q,t,R,hk,hq,ht,hgap,hdep,hstart,hlen,hbin,hroom,hR,hq'⟩ :=
    choices hp hr' hh hl hr (h d r hr' he) hz
  refine ⟨⟨K,q,t,R,hk,hq,ht,hgap,?_,hstart,hlen,hbin,hroom,?_⟩⟩
  · apply Nat.le_floor
    push_cast
    rw [← pow_succ',← log_le_log_iff (by positivity) (by positivity),
      log_pow,log_rpow (by positivity)]
    push_cast
    have ha : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_of_le_one_right
      (by positivity : (0:ℝ) ≤ K+((K:ℝ)+q+t)+1) ha]
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_succ]
  have hb := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2*((R:ℝ)+2))
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) q) hu).trans hq')
    (show 0 ≤ (R:ℝ)+1 by positivity)
  nlinarith only [hb,ht',hz',hl,hR,mul_le_mul_of_nonneg_right hR (by linarith : 0 ≤ log (log d))]

/-! ## Synchronizing the occupied blocks before a quiet interval -/
open scoped Classical

variable {s d r h Q R : ℕ} {P : ℝ} {S : Finset ℕ}

private theorem patterns (hQ : 0 < Q) (U : ℕ → Finset ℕ)
    (hu : ∀ i ∈ S, U i ⊆ range Q) (hr : ∀ i ∈ S, (U i).card ≤ R+1) :
    ∃ T ⊆ S, S.card ≤ T.card * ((R+2)*Q^(R+1)) ∧
      ∃ V ⊆ range Q, V.card ≤ R+1 ∧ ∀ i ∈ T, U i = V := by
  let L := (range (R+2)).biUnion fun k => powersetCard k (range Q)
  have hc : L.card ≤ (R+2)*Q^(R+1) := by
    refine card_biUnion_le.trans ?_
    conv_rhs => rw [← card_range (R+2),← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [card_powersetCard,card_range]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hQ (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hp (i) (hi : i ∈ S) : ∃ V ∈ L, U i = V := by
    refine ⟨U i,mem_biUnion.mpr ⟨(U i).card,mem_range.mpr (Nat.lt_succ_of_le (hr i hi)),?_⟩,rfl⟩
    exact mem_powersetCard.mpr ⟨hu i hi,rfl⟩
  obtain ⟨T,ht,hsize,he⟩ := large_fiber hp
  refine ⟨T,ht,hsize.trans (Nat.mul_le_mul_left _ hc),?_⟩
  rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
  · exact ⟨∅,by simp [e]⟩
  refine ⟨U i,hu i (ht hi),hr i (ht hi),fun j hj => ?_⟩
  obtain ⟨_,_,h₁,h₂⟩ := he j hj i hi
  exact h₁.trans h₂.symm

private theorem scale_depth {i k m : ℕ} (hk : 2*k ≤ m) (x : ℝ) :
    pairedChanges i k x ≤ activity i m x := by
  have hw : k ≤ width m := by
    apply Nat.le_log_of_pow_le (by decide)
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 3) hk)
    rw [pow_mul 3 2]
    exact Nat.pow_le_pow_left (by decide : 4 ≤ 3^2) k
  exact Nat.add_le_add (changes_mono _ _ (by omega)) (changes_mono _ _ (hw.trans (span_ge ..)))

theorem Schedule.select (a : Schedule d r h P) (hs : S ⊆ starts s d r) :
    ∃ T ⊆ S, (S.card:ℝ) ≤ T.card * exp (√(log d)) ∧
      ∃ m : ℕ, log d ≤ m ∧ 2^a.q*m ≤ testDepth d ∧
      ∃ x : ℕ → ℝ, (∀ i ∈ T, x i ∈ Set.Icc (1/3:ℝ) 1) ∧
        (∀ i ∈ T, pairedChanges i (2^a.t*(2^a.q*m)) (x i) = pairedChanges i (2^a.q*m) (x i)) ∧
        ∃ V ⊆ range (2^a.q), V.card ≤ a.R+1 ∧ ∀ i ∈ T, occupied i m (2^a.q) (x i) = V := by
  choose x hx hv using fun i => realizes i (testDepth d)
  let f := fun i j => pairedChanges i (2^(a.K+j)) (x i)
  have hm (i) (_ : i ∈ S) : Monotone (f i) :=
    fun _ _ h => paired_mono _ _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h _))
  have hb (i) (hi : i ∈ S) : f i (a.K+a.q+a.t) ≤ r :=
    (scale_depth a.depth _).trans ((hv i).le.trans (mem_filter.mp (hs hi)).2)
  obtain ⟨k,hk,U,hu,hsize,hgood⟩ := quiet_scale a.pos a.few a.none f hm hb
  let m := 2^(a.K+k)
  let Q := 2^a.q
  have e : 2^(a.K+(k+a.q)) = Q*m := by unfold Q m; rw [← pow_add]; congr 1; omega
  have e' : 2^(a.K+(k+a.q+a.t)) = 2^a.t*(Q*m) := by rw [← e,← pow_add]; congr 1; omega
  have hstep (i) (hi : i ∈ U) := hgood i hi
  simp only [f,e,e'] at hstep
  obtain ⟨T,ht,hc,V,hV,hv',he⟩ := patterns (by unfold Q; positivity : 0 < Q)
    (S := U) (fun i => occupied i m Q (x i)) (fun i _ => filter_subset _ _)
    (fun i hi => occupied_size (by unfold Q; positivity) (hstep i hi).1)
  refine ⟨T,ht.trans hu,?_,m,a.start.trans ?_,?_,x,fun i _ => hx i,
    fun i hi => (hstep i (ht hi)).2,V,hV,hv',he⟩
  · have h₁ := Nat.cast_le (α := ℝ) |>.mpr (hsize.trans (Nat.mul_le_mul_left 2 hc))
    push_cast at h₁
    refine h₁.trans ?_
    unfold Q
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left a.loss (Nat.cast_nonneg (α := ℝ) T.card))
    exact le_of_eq (by push_cast; ring)
  · unfold m
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)
  change Q*m ≤ _
  rw [← e]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show a.K+(k+a.q) ≤ a.K+(a.K+a.q+a.t)
    by omega)).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans a.depth)

end Erdos125
