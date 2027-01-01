module

public import Solution.Budget

/-! # A backward scan and its coding cost -/

@[expose] public section
noncomputable section
namespace Erdos125.Scan
open Finset Real

/-! ## A subadditive cost on the two digit orbits -/

def residue (x : ℝ) := |x-round x|

theorem res_nn (x) : 0 ≤ residue x := abs_nonneg _

theorem res_sub (x y : ℝ) : residue (x-y) ≤ residue x + residue y := by
  refine (round_le _ (round x - round y)).trans ?_
  rw [Int.cast_sub,sub_sub_sub_comm]
  exact abs_sub _ _

theorem res_sum {ι : Type} (S : Finset ι) (x : ι → ℝ) :
    residue (∑ i ∈ S, x i) ≤ ∑ i ∈ S, residue (x i) := by
  refine (round_le _ (∑ i ∈ S, round (x i))).trans ?_
  rw [Int.cast_sum,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem res_lip (x y : ℝ) : residue x ≤ |x-y| + residue y := by
  refine (round_le _ (round y)).trans ?_
  exact abs_sub_le _ _ _

theorem res_small {b : ℕ} (hb : b ≤ 4) {x : ℝ} (h : residue x < 1/8) :
    correction b x = 0 := by
  have he : |b*x - (↑(b * round x : ℤ):ℝ)| < 1/2 := by
    rw [Int.cast_mul,Int.cast_natCast,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold residue at h
    nlinarith [show (b:ℝ) ≤ 4 by exact_mod_cast hb,abs_nonneg (x-round x)]
  rw [correction,sub_eq_zero,round_eq_iff]
  exact ⟨by linarith [(abs_lt.mp he).1],by linarith [(abs_lt.mp he).2]⟩

private def track (b n : ℕ) (x : ℝ) := ∑ t ∈ range n, residue (x*b^t)

private theorem track_bounds {b : ℕ} (hb : 2 ≤ b) (hc : b ≤ 4) (n : ℕ) (x : ℝ) :
    (changes b n x:ℝ) ≤ 8*track b n x ∧ track b n x + residue x ≤ changes b n x + 1/2 := by
  constructor
  · rw [changes,Nat.cast_sum,track,mul_sum]
    refine sum_le_sum fun t _ => ?_
    split
    · simp [res_nn]
    next h =>
      rw [Nat.cast_one]
      linarith [le_of_not_gt (mt (res_small hc) h)]
  have key : track b n x + residue x ≤ changes b n x + residue (x*b^n) := by
    induction n with
    | zero => simp [track,changes]
    | succ n ih =>
      let u := x*b^n
      rw [track,sum_range_succ,changes,sum_range_succ,Nat.cast_add,
        show x*(b:ℝ)^(n+1) = b*(x*b^n) by ring]
      unfold track changes at ih
      split
      next h =>
        have he : residue (b*u) = b * residue u := by
          unfold residue
          rw [show round (b*u) = (b:ℤ)*round u from sub_eq_zero.mp h,Int.cast_mul,
            Int.cast_natCast,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        rw [Nat.cast_zero]
        unfold u at he
        nlinarith [res_nn (x*b^n),show (2:ℝ) ≤ b by exact_mod_cast hb]
      rw [Nat.cast_one]
      have hu : residue (x*b^n) ≤ 1/2 := abs_sub_round _
      linarith [res_nn (b*(x*b^n))]
  exact key.trans (add_le_add le_rfl (abs_sub_round _))

def tern (t : ℕ) (x : ℝ) := x*3^t

def quat (s t : ℕ) (x : ℝ) :=
  if span s t < span s (t+1) then ratio s * x * 4^span s t else 0

def toll (s : ℕ) (x : ℝ) (t : ℕ) := residue (tern t x) + residue (quat s t x)

theorem toll_nn (s x t) : 0 ≤ toll s x t := add_nonneg (res_nn _) (res_nn _)

theorem toll_sub (s t : ℕ) (x y : ℝ) :
    toll s (x-y) t ≤ toll s x t + toll s y t := by
  have h : quat s t (x-y) = quat s t x - quat s t y := by
    simp only [quat,mul_sub,sub_mul]; split <;> ring
  unfold toll tern
  rw [h,sub_mul,add_add_add_comm (residue (x*3^t))]
  exact add_le_add (res_sub ..) (res_sub ..)

theorem toll_sum {ι : Type} (s t : ℕ) (S : Finset ι) (x : ι → ℝ) :
    toll s (∑ i ∈ S, x i) t ≤ ∑ i ∈ S, toll s (x i) t := by
  have h : quat s t (∑ i ∈ S, x i) = ∑ i ∈ S, quat s t (x i) := by
    unfold quat
    split <;> simp_all only [mul_sum,sum_mul,sum_const_zero]
  unfold toll tern
  rw [h,sum_mul,sum_add_distrib]
  exact add_le_add (res_sum ..) (res_sum ..)

theorem span_add (s a t : ℕ) : span s (a+t) = span s a + span (s+a) t := by
  have h : Monotone width :=
    fun _ _ h => Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h)
  have := h (Nat.le_add_right s a)
  have := h (Nat.le_add_right (s+a) t)
  unfold span
  rw [← Nat.add_assoc]
  omega

theorem span_step (s t : ℕ) : span s (t+1) ≤ span s t + 1 := by
  rw [span_add]
  exact Nat.add_le_add_left (width_sub (Nat.le_succ (s+t)) |>.trans (by omega)) _

theorem toll_shift (s a t : ℕ) (x : ℝ) : toll s x (a+t) = toll (s+a) (tern a x) t := by
  have h : quat s (a+t) x = quat (s+a) t (tern a x) := by
    simp only [quat,Nat.add_assoc,span_add s a,Nat.add_lt_add_iff_left]
    split
    · rw [← ratio_shift,pow_add,tern]; field_simp
    rfl
  rw [toll,h,toll]
  simp only [tern,pow_add,mul_assoc]


private theorem quat_track (s n : ℕ) (x : ℝ) :
    ∑ t ∈ range n, residue (quat s t x) = track 4 (span s n) (ratio s*x) := by
  induction n with
  | zero => simp [track,span]
  | succ n ih =>
    rw [sum_range_succ,ih,quat]
    have h := span_step s n
    have h' : span s n ≤ span s (n+1) := span_mono s (Nat.le_succ n)
    split
    · rw [show span s (n+1) = span s n+1 by omega]
      simp [track,sum_range_succ]
    rw [show span s (n+1) = span s n by omega]
    simp [residue]

theorem toll_bounds (s n : ℕ) (x : ℝ) :
    (activity s n x:ℝ) ≤ 8 * ∑ t ∈ range n, toll s x t ∧
    ∑ t ∈ range n, toll s x t ≤ activity s n x + 1 := by
  have h := track_bounds (by decide : 2 ≤ 3) (by decide) n x
  have h' := track_bounds (by decide : 2 ≤ 4) le_rfl (span s n) (ratio s*x)
  simp only [toll,activity,Nat.cast_add,sum_add_distrib,quat_track]
  have ht : (∑ t ∈ range n, residue (tern t x)) = track 3 n x := by simp [track,tern]
  rw [ht]
  constructor <;> linarith [res_nn x,res_nn (ratio s*x)]

theorem toll_interval {s a n : ℕ} (_ha : a ≤ n) (x : ℝ) :
    (activity (s+a) (n-a) (tern a x):ℝ) ≤ 8 * ∑ t ∈ Ico a n, toll s x t := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [toll_shift]
  exact (toll_bounds ..).1

def Pass (s n : ℕ) (x : ℝ) (a : ℕ) :=
  16 * (∑ t ∈ Ico a n, toll s x t) < defect (s+a) (n-a)

private theorem exclude {s n a : ℕ} {x y : ℝ} (ha : a ≤ n) (hx : Pass s n x a)
    (hy : Pass s n y a) (hm : tern a (x-y) ∈ Set.Icc (1/3:ℝ) 1) : False := by
  have hl : (defect (s+a) (n-a):ℝ) ≤ (activity (s+a) (n-a) (tern a (x-y)):ℝ) :=
    Nat.cast_le.mpr (Nat.sInf_le (Set.mem_image_of_mem _ hm))
  have hu := sum_le_sum (s := Ico a n) fun t _ => toll_sub s t x y
  rw [sum_add_distrib] at hu
  unfold Pass at hx hy
  linarith [toll_interval (s := s) ha (x-y)]

theorem pass_close {s n a b : ℕ} {x y : ℝ} (ha : a ≤ b) (hb : b ≤ n)
    (hx : ∀ t ∈ Ico a b, Pass s n x t) (hy : ∀ t ∈ Ico a b, Pass s n y t)
    (h : |x-y| * 3^a ≤ 1) : |x-y| * 3^b ≤ 1 := by
  induction b,ha using Nat.le_induction with
  | base => exact h
  | succ b ha ih =>
    have hs := Ico_subset_Ico_right (a := a) (Nat.le_succ b)
    have hi := ih (by omega) (fun t ht => hx t (hs ht)) (fun t ht => hy t (hs ht))
    by_contra! hh
    rw [pow_succ,← mul_assoc] at hh
    have he : b ∈ Ico a (b+1) := mem_Ico.mpr ⟨ha,Nat.lt_succ_self _⟩
    rcases le_total y x with hxy|hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hi hh
      exact exclude (by omega) (hx b he) (hy b he) ⟨by unfold tern; linarith,hi⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)] at hi hh
    exact exclude (by omega) (hy b he) (hx b he) ⟨by unfold tern; linarith,hi⟩

/-! ## Finite codes with real lengths

Lengths are measured in nats. For each distinct output we may pick
the cheapest representative. This lets us compose descriptions even
when a length depends on more than the output being sent.
-/

section
open scoped Classical

variable {Ω α β : Type} {S T : Finset Ω} {X : Ω → α} {Y : Ω → β} {c d : Ω → ℝ}

def Kraft (S : Finset Ω) (X : Ω → α) (c : Ω → ℝ) :=
  ∀ T ⊆ S, Set.InjOn X ↑T → ∑ u ∈ T, exp (-c u) ≤ 1

def Fixed (S : Finset Ω) (X : Ω → α) := ∀ u ∈ S, ∀ v ∈ S, X u = X v

theorem Fixed.subset (h : Fixed S X) (ht : T ⊆ S) : Fixed T X :=
  fun _ hu _ hv => h _ (ht hu) _ (ht hv)

theorem Kraft.weaken (h : Kraft S X c) (ht : T ⊆ S) (he : ∀ u ∈ T, c u ≤ d u) :
    Kraft T X d := by
  intro U hu hi
  exact (sum_le_sum (fun u h => exp_le_exp.mpr (neg_le_neg (he u (hu h))))).trans
    (h U (hu.trans ht) hi)

theorem Kraft.of_map (h : Kraft S X c)
    (f : β → Ω) {U : Finset β} (hf : ∀ u ∈ U, f u ∈ S) :
    Kraft U (X ∘ f) (c ∘ f) := by
  intro V hv hi
  have he : Set.InjOn f ↑V := fun _ ha _ hb e => hi ha hb (congrArg X e)
  simp only [Function.comp_apply]
  rw [← sum_image (f := fun x => exp (-c x)) he]
  apply h
  · exact image_subset_iff.mpr fun _ ha => hf _ (hv ha)
  intro a ha b hb he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact congrArg f (hi hu hv he)

theorem kraft_card {C : ℝ} (h : ∀ T ⊆ S, Set.InjOn X ↑T → (T.card:ℝ) ≤ exp C) :
    Kraft S X (fun _ => C) := by
  intro T ht hi
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  exact h T ht hi

theorem kraft_bound {C : ℝ} (h : ∀ T ⊆ S, Set.InjOn X ↑T → ∑ u ∈ T, exp (-c u) ≤ exp C) :
    Kraft S X (fun u => C + c u) := by
  intro T ht hi
  simp only [neg_add,exp_add,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h _ ht hi) (exp_pos _).le).trans_eq
    (by rw [← exp_add,neg_add_cancel,exp_zero])

theorem Kraft.reps (h : Kraft S X c) (ht : T ⊆ S) :
    ∃ w : α → ℝ, (∑ a ∈ T.image X, w a) ≤ 1 ∧
      ∀ u ∈ T, exp (-c u) ≤ w (X u) := by
  by_cases hne : T.Nonempty
  · have he (a) (ha : a ∈ T.image X) : (T.filter fun u => X u = a).Nonempty := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
    let : Nonempty Ω := ⟨hne.choose⟩
    choose! f hf hm using fun a ha => exists_min_image _ c (he a ha)
    have hx (a) (ha : a ∈ T.image X) := (mem_filter.mp (hf a ha)).2
    have hi : Set.InjOn f ↑(T.image X) :=
      fun a ha b hb e => (hx a ha).symm.trans ((congrArg X e).trans (hx b hb))
    refine ⟨fun a => exp (-c (f a)),?_,fun u hu =>
      exp_le_exp.mpr (neg_le_neg (hm _ (mem_image_of_mem X hu) u (mem_filter.mpr ⟨hu,rfl⟩)))⟩
    rw [← sum_image (f := fun u => exp (-c u)) hi]
    apply h
    · exact image_subset_iff.mpr fun a ha => ht (mem_filter.mp (hf a ha)).1
    intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact congrArg f ((hx a ha).symm.trans (he.trans (hx b hb)))
  simp [not_nonempty_iff_eq_empty.mp hne]

theorem Kraft.bind (h : Kraft S X c)
    (k : ∀ T ⊆ S, Fixed T X → Kraft T Y d) :
    Kraft S Y (fun u => c u + d u) := by
  intro T ht hi
  obtain ⟨w,hw,hc⟩ := h.reps ht
  rw [← sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem X hu :
    ∀ u ∈ T, X u ∈ T.image X)]
  refine (sum_le_sum ?_).trans hw
  intro a ha
  let U := T.filter (fun u => X u = a)
  have hu : U ⊆ T := filter_subset _ _
  have he (u) (h : u ∈ U) : X u = a := (mem_filter.mp h).2
  have hh := k U (hu.trans ht) (fun u h v h' => (he u h).trans (he v h').symm)
    U (Subset.refl _) (hi.mono hu)
  obtain ⟨u,hu',rfl⟩ := mem_image.mp ha
  have hw' := (exp_pos _).le.trans (hc _ hu')
  refine le_trans ?_ (mul_le_of_le_one_right hw' hh)
  rw [mul_sum]
  refine sum_le_sum (fun v hv => ?_)
  rw [neg_add,exp_add,← he v hv]
  exact mul_le_mul_of_nonneg_right (hc _ (hu hv)) (exp_pos _).le

end

/-! ## Ternary prefixes and the cost of extending them -/

section
open scoped Classical

def tag (n : ℕ) (x : ℝ) := round (tern n x)

variable {a b n s : ℕ} {x y : ℝ} {S : Finset ℝ}

theorem tag_close (h : tag a x = tag a y) : |x-y| * 3^a ≤ 1 := by
  have hx := abs_le.mp (abs_sub_round (tern a x))
  have hy := abs_le.mp (abs_sub_round (tern a y))
  unfold tag at h
  rw [h] at hx
  rw [← abs_of_pos (by positivity : (0:ℝ) < 3^a),← abs_mul,sub_mul]
  unfold tern at hx hy
  exact abs_le.mpr (by constructor <;> linarith)

theorem tag_step (n : ℕ) (x : ℝ) :
    tag (n+1) x = 3*tag n x + correction 3 (tern n x) := by
  simp [tag,correction,show tern (n+1) x = 3*tern n x by unfold tern; ring]

theorem digit_bound (x : ℝ) : -1 ≤ correction 3 x ∧ correction 3 x ≤ 1 := by
  have h : -(2:ℝ) < correction 3 x ∧ (correction 3 x:ℝ) < 2 := by
    have h₁ := sub_half_lt_round x
    have h₂ := round_le_add_half x
    have h₃ := sub_half_lt_round (3*x)
    have h₄ := round_le_add_half (3*x)
    unfold correction
    push_cast
    constructor <;> linarith
  have : -(2:ℤ) < correction 3 x ∧ correction 3 x < 2 := by exact_mod_cast h
  omega

theorem tag_prefix (hab : a ≤ b) (h : tag b x = tag b y) : tag a x = tag a y := by
  induction b,hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    rw [tag_step,tag_step] at h
    exact ih (by have := digit_bound (tern b x); have := digit_bound (tern b y); omega)

theorem tag_card {M : ℕ} (h : ∀ x ∈ S, ∀ y ∈ S, |x-y| * 3^n ≤ M)
    (hi : Set.InjOn (tag n) ↑S) : S.card ≤ M+2 := by
  by_cases he : S.Nonempty
  · obtain ⟨x,hx,hmin⟩ := S.exists_min_image (tag n) he
    have hs : S.image (tag n) ⊆ Icc (tag n x) (tag n x + M +1) := by
      intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      refine mem_Icc.mpr ⟨hmin _ hy,?_⟩
      have hh := h y hy x hx
      rw [← abs_of_pos (by positivity : 0 < (3:ℝ)^n),← abs_mul,sub_mul] at hh
      have hu : (tag n y:ℝ) ≤ tag n x + M + 1 := by
        unfold tag tern
        linarith [round_le_add_half (y*3^n),sub_half_lt_round (x*3^n),(abs_le.mp hh).2]
      exact_mod_cast hu
    have hh := card_le_card hs
    rw [card_image_of_injOn hi,Int.card_Icc] at hh
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

theorem extend_tag (hab : a ≤ b) (h : Fixed S (tag a)) :
    Kraft S (tag b) (fun _ => 2*(↑(b-a:ℕ):ℝ)+3) := by
  apply kraft_card
  intro T ht hi
  have hh : T.card ≤ 3^(b-a)+2 := by
    refine tag_card (fun x hx y hy => ?_) hi
    have hu := tag_close (h _ (ht hx) _ (ht hy))
    push_cast
    simpa [mul_assoc,← pow_add,Nat.add_sub_of_le hab] using
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (3:ℝ)^(b-a))
  refine (Nat.cast_le.mpr hh).trans ?_
  push_cast
  rw [exp_add,mul_comm (2:ℝ),exp_natCast_mul]
  have hl : (3:ℝ)^(b-a) ≤ exp 2 ^ (b-a) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  nlinarith [one_le_pow₀ (one_le_exp (by norm_num : (0:ℝ) ≤ 2)) (n := b-a),add_one_le_exp 3]

theorem pass_tag (hab : a ≤ b) (hb : b ≤ n) (h : Fixed S (tag a))
    (hp : ∀ x ∈ S, ∀ t ∈ Ico a b, Pass s n x t) : Kraft S (tag b) (fun _ => 3) := by
  apply kraft_card
  intro T ht hi
  have hh : T.card ≤ 1 + 2 := tag_card (fun x hx y hy => by
    rw [Nat.cast_one]
    exact pass_close hab hb (hp _ (ht hx)) (hp _ (ht hy))
      (tag_close (h _ (ht hx) _ (ht hy)))) hi
  exact (Nat.cast_le.mpr hh).trans (by push_cast; linarith [add_one_le_exp 3])

end

/-! ## A backward scan and its free blocks -/

section
open scoped Classical

def Trace (s H : ℕ) (x : ℝ) : ℕ → List ℕ → Prop
  | n, [] => ∀ t ∈ Ico 0 (n-H), Pass s n x t
  | n, a::l => a+H < n ∧ ¬ Pass s n x a ∧
      (∀ t ∈ Ico (a+1) (n-H), Pass s n x t) ∧ Trace s H x a l

def lastBlock (H n : ℕ) := Ico (n-H) n

def slots (H : ℕ) : ℕ → List ℕ → Finset ℕ
  | n, [] => lastBlock H n
  | n, a::l => slots H a l ∪ lastBlock H n

variable {s H n a : ℕ} {x : ℝ} {l : List ℕ}

theorem scan_exists (s H : ℕ) (x : ℝ) (n : ℕ) : ∃ l, Trace s H x n l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let T := (range (n-H)).filter (fun t => ¬ Pass s n x t)
    by_cases h : T.Nonempty
    · let a := T.max' h
      obtain ⟨ha,hf⟩ := mem_filter.mp (T.max'_mem h)
      have ht : a < n-H := mem_range.mp ha
      obtain ⟨l,hl⟩ := ih a (by omega)
      refine ⟨a::l,?_⟩
      rw [Trace]
      refine ⟨by omega,hf,fun t ht => ?_,hl⟩
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
      exact of_not_not fun hn => (Nat.not_le.mpr h₁)
        (T.le_max' _ (mem_filter.mpr ⟨mem_range.mpr h₂,hn⟩))
    refine ⟨[],?_⟩
    rw [Trace]
    exact fun t ht => of_not_not fun hn => h ⟨t,mem_filter.mpr
      ⟨mem_range.mpr (mem_Ico.mp ht).2,hn⟩⟩

def scan (s H n : ℕ) (x : ℝ) := (scan_exists s H x n).choose

theorem traced (s H n : ℕ) (x : ℝ) : Trace s H x n (scan s H n x) :=
  (scan_exists s H x n).choose_spec

theorem Trace.fits (h : Trace s H x n l) : Fits H n l := by
  induction l generalizing n with
  | nil => trivial
  | cons t l ih =>
    rw [Trace] at h
    exact ⟨h.1,ih h.2.2.2⟩

theorem Trace.fee_le (h : Trace s H x n l) : fee s n l ≤ 16 * ∑ t ∈ range n, toll s x t := by
  induction l generalizing n with
  | nil => exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => toll_nn ..)
  | cons t l ih =>
    rw [Trace] at h
    obtain ⟨ht,hf,_,h⟩ := h
    change (defect (s+t) (n-t):ℝ) + fee s t l ≤ _
    rw [← sum_range_add_sum_Ico _ (by omega : t ≤ n)]
    unfold Pass at hf
    linarith [ih h,not_lt.mp hf]

theorem Fits.inside (h : Fits H n l) : slots H n l ⊆ range n := by
  induction l generalizing n with
  | nil => intro i hi; exact mem_range.mpr (mem_Ico.mp hi).2
  | cons t l ih =>
    rw [Fits] at h
    rw [slots]
    exact union_subset ((ih h.2).trans (range_mono (by omega)))
      (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)

theorem Fits.separate (h : Fits H n (a::l)) : Disjoint (slots H a l) (lastBlock H n) := by
  rw [Fits] at h
  exact disjoint_left.mpr fun _ hi ht => by
    have := mem_range.mp (h.2.inside hi)
    have := (mem_Ico.mp ht).1
    omega

theorem slots_size (H n : ℕ) (l : List ℕ) : (slots H n l).card ≤ H*(l.length+1) := by
  have hu (m) : (lastBlock H m).card ≤ H := by rw [lastBlock,Nat.card_Ico]; omega
  induction l generalizing n with
  | nil => simpa [slots] using hu n
  | cons a l ih =>
    rw [slots,List.length_cons,Nat.mul_succ]
    exact (card_union_le _ _).trans (Nat.add_le_add (ih a) (hu n))

variable {C δ : ℝ}

def listCost (C δ : ℝ) (s H n : ℕ) (l : List ℕ) :=
  C*(level n+1) + δ*fee s n l - level H*l.length

theorem Budget.kraft (h : Budget δ C H) (s n : ℕ) (S : Finset ℝ) :
    Kraft S (scan s H n) (fun x => listCost C δ s H n (scan s H n x)) := by
  intro T _ hi
  have ht := h.2.2 s n (T.image (scan s H n)) (by
    intro l hl
    obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    exact (traced ..).fits)
  rw [sum_image hi] at ht
  apply le_of_mul_le_mul_left _ (exp_pos (C*(level n+1)))
  rw [mul_sum,mul_one]
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) ht
  simp only [← exp_add,listCost]
  congr 1
  ring

theorem Budget.length (h : Budget δ C H) (hl : Fits H n l) (s : ℕ) :
    level H * (l.length:ℝ) ≤ C*(level n+1) + δ*fee s n l := by
  have he := h.2.2 s n {l} (by simpa)
  rw [sum_singleton,exp_le_exp] at he
  linarith

end

/-! ## Coding ternary endpoints from a scan -/
open scoped Classical

variable {S : Finset ℝ} {H s n : ℕ} {l : List ℕ} {B C D δ : ℝ} {f : ℝ → ℕ → ℝ}

def BlockCode (H : ℕ) (B : ℝ) (f : ℝ → ℕ → ℝ) :=
  ∀ n, ∀ T : Finset ℝ, Fixed T (tag (n-H)) →
    Kraft T (tag n) (fun x => B + ∑ t ∈ lastBlock H n, f x t)

theorem trace_code (hb : BlockCode H B f) (h₀ : Fixed S (tag 0))
    (ht : ∀ x ∈ S, Trace s H x n l) :
    Kraft S (tag n) (fun x => (B+8)*(l.length+1) + ∑ t ∈ slots H n l, f x t) := by
  by_cases hne : S.Nonempty
  swap
  · intro T h _
    simp [subset_empty.mp (not_nonempty_iff_eq_empty.mp hne ▸ h : T ⊆ ∅)]
  induction l generalizing n with
  | nil =>
    have hp := pass_tag (Nat.zero_le _) (Nat.sub_le n H) h₀ (s := s)
      (fun x hx => by simpa [Trace] using ht x hx)
    refine (hp.bind (fun T _ => hb n T)).weaken (Subset.refl _) ?_
    intro x _
    simp only [List.length_nil,Nat.cast_zero,slots]
    linarith
  | cons a l ih =>
    have he (x) (hx : x ∈ S) := (show _ ∧ _ ∧ _ ∧ Trace s H x a l from ht x hx)
    obtain ⟨x,hx⟩ := hne
    have ha := (he x hx).1
    have hsub := ih (fun u hu => (he u hu).2.2.2)
    have hs := hsub.bind (fun T _ h => extend_tag (Nat.le_succ a) h)
    have hp := hs.bind (fun T h h' => pass_tag (by omega) (Nat.sub_le n H) h' (s := s)
      (fun u hu => (he u (h hu)).2.2.1))
    refine (hp.bind (fun T _ => hb n T)).weaken (Subset.refl _) ?_
    intro u _
    rw [slots,sum_union (ht x hx).fits.separate,List.length_cons,Nat.cast_succ,show a.succ - a = 1 by omega]
    push_cast
    linarith

theorem scan_code (h : Budget δ C H) (hb : BlockCode H B f) (hd : 1 ≤ D)
    (hl : B+8 ≤ D * level H) (h₀ : Fixed S (tag 0)) (s n : ℕ) :
    Kraft S (tag n) (fun x =>
      D*(C*(level n+1)+level H + δ*fee s n (scan s H n x)) +
      ∑ t ∈ slots H n (scan s H n x), f x t) := by
  let cost := fun x => (B+8)*((scan s H n x).length+1:ℝ) +
    ∑ t ∈ slots H n (scan s H n x), f x t
  have he (T) (ht : T ⊆ S) (hf : Fixed T (scan s H n)) : Kraft T (tag n) cost := by
    by_cases hne : T.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hh (u) (hu : u ∈ T) : Trace s H u n (scan s H n x) := by
        rw [hf _ hx _ hu]; exact traced ..
      refine (trace_code hb (h₀.subset ht) hh).weaken (Subset.refl _) ?_
      intro u hu
      unfold cost
      rw [hf _ hx _ hu]
    intro U hu _
    simp [subset_empty.mp (not_nonempty_iff_eq_empty.mp hne ▸ hu : U ⊆ ∅)]
  refine ((h.kraft s n S).bind he).weaken (Subset.refl _) ?_
  intro x _
  let l := scan s H n x
  have hn := h.length (traced s H n x).fits s
  have hu := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hn) (sub_nonneg.mpr hd)
  have hv := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (l.length:ℝ)+1)
  unfold cost listCost
  unfold l at hv
  linarith only [hu,hv]

def WordBound (A : ℝ) :=
  ∀ (S : Finset ℝ), Fixed S (tag 0) → ∀ s n,
    Kraft S (tag n) (fun x => A*(level n+1) + A*∑ t ∈ range n, toll s x t)

theorem word_bound (wc : WindowCount) : ∃ A, 1 ≤ A ∧ WordBound A := by
  obtain ⟨H,C,hC,h⟩ := budget wc zero_lt_one
  let D : ℝ := 2*H+11
  let A := D*(C+level H+16)
  have hd : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) H]
  have hd₀ := zero_le_one.trans hd
  have ha : D*(C+level H) ≤ A ∧ 16*D ≤ A := by
    unfold A
    have ht := Nat.cast_nonneg (α := ℝ) (level H)
    constructor <;> nlinarith
  refine ⟨A,by linarith [ha.2],fun S h₀ s n => ?_⟩
  have hb : BlockCode H (2*H+3) (fun _ _ => 0) := by
    intro m T ht
    refine (extend_tag (Nat.sub_le m H) ht).weaken (Subset.refl _) ?_
    intro u _
    simp only [sum_const_zero,add_zero]
    gcongr
    omega
  have hl : 2*(H:ℝ)+3+8 ≤ D*level H := by
    have hh : (1:ℝ) ≤ level H := by exact_mod_cast h.2.1
    exact (by unfold D; linarith : 2*(H:ℝ)+3+8 ≤ D).trans (le_mul_of_one_le_right hd₀ hh)
  refine (scan_code h hb hd hl h₀ s n).weaken (Subset.refl _) ?_
  intro x _
  simp only [sum_const_zero,one_mul,add_zero]
  have hf := mul_le_mul_of_nonneg_left (traced s H n x).fee_le hd₀
  have hl' := mul_le_mul_of_nonneg_right ha.1 (by positivity : 0 ≤ (level n:ℝ)+1)
  have hq := mul_le_mul_of_nonneg_right ha.2
    (sum_nonneg (s := range n) fun t _ => toll_nn s x t)
  linarith only [hf,hl',hq,show 0 ≤ D*level H*level n by positivity]

end Erdos125.Scan
