module

public import Solution.Products
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

/-! # Encoding ratios in a number field -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real Filter

/-! ## Integer coordinates of fractions

Keep integral numerators and denominators throughout. Equality of two
vectors means that the cross products generate the same principal ideal.
-/

section
open UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R]

def orders (a : R) := factorization (Ideal.span {a})

theorem orders_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    orders (a*b) = orders a + orders b := by
  unfold orders
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact factorization_mul (by simp [ha]) (by simp [hb])

theorem rebuild {a : R} (ha : a ≠ 0) (P : Finset (Ideal R)) (hp : (orders a).support ⊆ P) :
    ∏ p ∈ P, p ^ orders a p = Ideal.span {a} := by
  have he : ∏ p ∈ (orders a).support, p ^ orders a p = Ideal.span {a} := by
    simp only [orders, support_factorization, factorization_eq_count, ← prod_multiset_count]
    exact Ideal.prod_normalizedFactors_eq_self (by simp [ha])
  exact (prod_subset hp (fun p _ h => by simp [Finsupp.notMem_support_iff.mp h])).symm.trans he

variable {S : Finset ℕ} {a b : ℕ → R}

def primeList (S : Finset ℕ) (a b : ℕ → R) :=
  S.biUnion fun i => (orders (a i)).support ∪ (orders (b i)).support

theorem primeList_mem {i} (hi : i ∈ S) :
    (orders (a i)).support ⊆ primeList S a b ∧ (orders (b i)).support ⊆ primeList S a b :=
  ⟨fun _ hp => mem_biUnion.mpr ⟨i,hi,mem_union_left _ hp⟩,
   fun _ hp => mem_biUnion.mpr ⟨i,hi,mem_union_right _ hp⟩⟩

theorem primeList_prime {p} (hp : p ∈ primeList S a b) : Prime p := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  simp only [orders,mem_union,support_factorization,Multiset.mem_toFinset] at hi
  exact hi.elim (prime_of_normalized_factor p) (prime_of_normalized_factor p)

def idealCode (S : Finset ℕ) (a b : ℕ → R) (i : ℕ) (p : ↥(primeList S a b)) : ℤ :=
  orders (a i) p - (orders (b i) p : ℤ)

theorem idealCode_eq {i j} (hi : i ∈ S) (hj : j ∈ S)
    (hn : ∀ k ∈ S, a k ≠ 0 ∧ b k ≠ 0)
    (he : idealCode S a b i = idealCode S a b j) :
    Associated (a i * b j) (a j * b i) := by
  have h (p : Ideal R) : orders (a i * b j) p = orders (a j * b i) p := by
    rw [orders_mul (hn i hi).1 (hn j hj).2,orders_mul (hn j hj).1 (hn i hi).2,
      add_apply,add_apply]
    by_cases hp : p ∈ primeList S a b
    · have hh := congrFun he ⟨p,hp⟩
      unfold idealCode at hh
      dsimp at hh
      omega
    · have z {k} (hk : k ∈ S) : orders (a k) p = 0 ∧ orders (b k) p = 0 :=
        ⟨Finsupp.notMem_support_iff.mp (fun h => hp ((primeList_mem hk).1 h)),
         Finsupp.notMem_support_iff.mp (fun h => hp ((primeList_mem hk).2 h))⟩
      simp [(z hi).1,(z hi).2,(z hj).1,(z hj).2]
  apply Ideal.span_singleton_eq_span_singleton.mp
  rw [← rebuild (mul_ne_zero (hn i hi).1 (hn j hj).2) _ (Subset.refl _),
    ← rebuild (mul_ne_zero (hn j hj).1 (hn i hi).2) _ (Subset.refl _),Finsupp.ext h]

private theorem orders_prod {ι : Type} (t : Finset ι) (f : ι → R) (hn : ∀ i, f i ≠ 0) :
    orders (∏ i ∈ t, f i) = ∑ i ∈ t, orders (f i) := by
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,orders,Ideal.span_singleton_one,← Ideal.one_eq_top,factorization_one]
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi,orders_mul (hn i) (prod_ne_zero_iff.mpr fun j _ => hn j),ih]

theorem idealCode_sum {h : ℕ} (hn : ∀ k ∈ S, a k ≠ 0 ∧ b k ≠ 0)
    {f g : Fin h → ℕ} (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S)
    (he : (∏ j, a (f j)) * (∏ j, b (g j)) = (∏ j, a (g j)) * (∏ j, b (f j)))
    (p : ↥(primeList S a b)) :
    ∑ j, idealCode S a b (f j) p = ∑ j, idealCode S a b (g j) p := by
  have eq := congrArg orders he
  rw [← prod_mul_distrib,← prod_mul_distrib,
    orders_prod _ _ (fun i => mul_ne_zero (hn _ (hf i)).1 (hn _ (hg i)).2),
    orders_prod _ _ (fun i => mul_ne_zero (hn _ (hg i)).1 (hn _ (hf i)).2)] at eq
  have hh := DFunLike.congr_fun eq p.val
  simp only [sum_apply,orders_mul (hn _ (hf _)).1 (hn _ (hg _)).2,
    orders_mul (hn _ (hg _)).1 (hn _ (hf _)).2,add_apply,sum_add_distrib] at hh
  simp only [idealCode,sum_sub_distrib,← Nat.cast_sum]
  omega

end

/-! ## A uniform bound for the number of ideal divisors

A fixed factorial accounts for all primes below a fixed norm. The loss
on larger primes can be made an arbitrarily small power of the norm.
-/

section
open NumberField UniqueFactorizationMonoid
open scoped Classical

private theorem one_factor {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hm : exp (1/δ) ≤ M)
    {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    log (e+1 : ℝ) ≤ δ * log ((q:ℝ)^e) +
      if q ≤ M then log (1+1/(δ*log 2)) else 0 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hl := log_le_log (by norm_num) hq'
  have ht : 0 < log 2 := log_pos (by norm_num)
  rw [log_pow,← mul_assoc,mul_comm δ, mul_assoc]
  split
  · have h : (0:ℝ) < δ*log 2 := by positivity
    rw [← exp_le_exp,exp_log (by positivity),exp_add,exp_log (by positivity)]
    calc
      _ ≤ (e*(δ*log 2)+1) * (1+1/(δ*log 2)) := by
        field_simp
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e) (sq_nonneg (δ*log 2))]
      _ ≤ _ := by
        gcongr
        exact le_trans (add_le_add_left (by gcongr : (e:ℝ)*(δ*log 2) ≤ e*(δ*log q)) 1)
          (add_one_le_exp _)
  · rename_i h
    have hu := (le_log_iff_exp_le (by linarith : (0:ℝ) < q)).mpr
      (hm.trans (Nat.cast_le.mpr (not_le.mp h).le))
    have hb := (div_le_iff₀ hδ).mp hu
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (e:ℝ)+1),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) e)]

variable {F : Type} [Field F] [NumberField F]

private theorem norm_two {p : Ideal (𝓞 F)} (hp : Prime p) : 2 ≤ Ideal.absNorm p := by
  have h : Ideal.absNorm p ≠ 0 := fun he => hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp he)
  have h' : Ideal.absNorm p ≠ 1 :=
    fun he => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp he))
  omega

theorem norm_powers {a : 𝓞 F} (ha : a ≠ 0) {P : Finset (Ideal (𝓞 F))}
    (hp : (orders a).support ⊆ P) :
    ∏ p ∈ P, Ideal.absNorm p ^ orders a p = (Algebra.norm ℤ a).natAbs := by
  simpa only [map_prod,map_pow,Ideal.absNorm_span_singleton] using
    congrArg Ideal.absNorm (rebuild ha P hp)

private theorem small_ideals {D : ℕ} (hd : Module.finrank ℚ F ≤ D)
    {P : Finset (Ideal (𝓞 F))} (hp : ∀ p ∈ P, Prime p) (M : ℕ) :
    (P.filter fun p => Ideal.absNorm p ≤ M).card ≤ M.factorial ^ D := by
  let u : 𝓞 F := M.factorial
  have hu : u ≠ 0 := by unfold u; exact_mod_cast (Nat.factorial_pos M).ne'
  have h : (P.filter fun p => Ideal.absNorm p ≤ M) ⊆ (orders u).support := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hn := norm_two (hp p h₁)
    rw [orders,support_factorization,Multiset.mem_toFinset,
      Ideal.mem_normalizedFactors_iff (by simp [hu])]
    refine ⟨Ideal.isPrime_of_prime (hp p h₁),le_trans ?_ (Ideal.span_singleton_absNorm_le _)⟩
    exact Ideal.span_singleton_le_span_singleton.mpr
      (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) h₂))
  let T := (orders u).support
  refine (card_le_card h).trans (Nat.lt_two_pow_self.le.trans ?_)
  calc
    2^T.card = ∏ _p ∈ T, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ T, Ideal.absNorm p ^ orders u p := by
      apply Finset.prod_le_prod
      intro p hpt
      have hq := norm_two (prime_of_normalized_factor p
        (show p ∈ normalizedFactors (Ideal.span {u}) by simpa only [T,orders,support_factorization,Multiset.mem_toFinset] using hpt))
      exact hq.trans (Nat.le_self_pow (Finsupp.mem_support_iff.mp hpt) _)
    _ = M.factorial ^ Module.finrank ℚ F := by
      rw [norm_powers hu (Subset.refl _),← Ideal.absNorm_span_singleton,Ideal.absNorm_span_natCast,
        RingOfIntegers.rank]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.factorial_pos M) hd

private theorem divisors {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hm : exp (1/δ) ≤ M)
    {D : ℕ} (hd : Module.finrank ℚ F ≤ D) {P : Finset (Ideal (𝓞 F))}
    (hp : ∀ p ∈ P, Prime p) (e : Ideal (𝓞 F) → ℕ) :
    log (∏ p ∈ P, (e p+1 : ℝ)) ≤
    δ * log (∏ p ∈ P, (Ideal.absNorm p:ℝ)^e p) +
    (M.factorial ^ D : ℕ) * log (1+1/(δ*log 2)) := by
  have hpos (p) (h : p ∈ P) : 0 < (Ideal.absNorm p:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (norm_two (hp p h)))
  rw [log_prod (fun p _ => by positivity),log_prod (fun p h => (pow_pos (hpos p h) _).ne')]
  refine (Finset.sum_le_sum (fun p h => one_factor hδ hm (norm_two (hp p h)) (e p))).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (small_ideals hd hp M))
    (log_nonneg (by simpa using (show 0 ≤ 1/(δ*log 2) by positivity))))

theorem idealCode_size (D : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ (S : Finset ℕ) (a b : ℕ → 𝓞 K) (i : ℕ), i ∈ S → a i ≠ 0 → b i ≠ 0 →
      ((Algebra.norm ℤ (a i)).natAbs:ℝ) * (Algebra.norm ℤ (b i)).natAbs ≤ exp (A*n) →
      (boxSize (idealCode S a b i):ℝ) ≤ exp (ε*n) := by
  let δ := ε/(2*A)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (exp (1/δ))
  let C := (M.factorial ^ D : ℕ) * log (1+1/(δ*log 2))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*C/ε)]
    with n hn
  intro K _ _ hd S a b i hi ha hb hab
  let P := primeList S a b
  let e := fun p => orders (a i) p + orders (b i) p
  have hp : ∀ p ∈ P, Prime p := fun _ h => primeList_prime h
  have h₁ : boxSize (idealCode S a b i) ≤ ∏ p ∈ P, (e p + 1) := by
    rw [boxSize,← prod_attach P]
    apply Finset.prod_le_prod
    intro p _
    exact Nat.add_le_add_right (Int.natAbs_sub_le (↑(orders (a i) p.val)) (↑(orders (b i) p.val))) _
  refine (Nat.cast_le.mpr h₁).trans ?_
  push_cast
  rw [← log_le_iff_le_exp (by positivity)]
  refine (divisors hδ hM.le hd hp e).trans ?_
  have h₂ : (∏ p ∈ P, (Ideal.absNorm p:ℝ)^e p) ≤ exp (A*n) := by
    simp only [e,pow_add,prod_mul_distrib,← Nat.cast_pow,← Nat.cast_prod]
    rwa [norm_powers ha (primeList_mem hi).1,norm_powers hb (primeList_mem hi).2]
  have h₃ : 0 < ∏ p ∈ P, (Ideal.absNorm p:ℝ)^e p := by
    exact Finset.prod_pos fun p h => pow_pos (Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide) (norm_two (hp p h)))) _
  have h₄ : δ * (A*n) = ε*n/2 := by unfold δ; field_simp
  change _ + C ≤ _
  linarith [(div_le_iff₀ hε).mp hn,mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp h₃).mpr h₂) hδ.le]

end

/-! ## Separating units by a finite cover of one annulus -/

section
open scoped Classical

theorem large_fiber {α β : Type} {S : Finset α} {T : Finset β}
    {P : α → β → Prop} (hp : ∀ i ∈ S, ∃ t ∈ T, P i t) :
    ∃ U ⊆ S, S.card ≤ U.card * T.card ∧
      ∀ i ∈ U, ∀ j ∈ U, ∃ t ∈ T, P i t ∧ P j t := by
  rcases T.eq_empty_or_nonempty with rfl | h
  · have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by simpa using hp i hi
    exact ⟨∅, by simp [this]⟩
  let F := fun t => S.filter fun i => P i t
  obtain ⟨t,ht,hm⟩ := exists_max_image T (fun y => (F y).card) h
  refine ⟨F t,filter_subset _ _,?_,fun _ hi _ hj =>
    ⟨t,ht,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩
  have hsub : S ⊆ T.biUnion F := by
    intro i hi
    obtain ⟨y,hy,hp'⟩ := hp i hi
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hi,hp'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa [mul_comm] using Finset.sum_le_sum (s := T) hm

private def covers (z : ℂ) (p : ℤ × ℂ) :=
  ⌊log ‖z‖⌋ = p.1 ∧ dist (z / (exp p.1:ℂ)) p.2 < 1/2

private theorem close {z w : ℂ} {p : ℤ × ℂ} (hz : covers z p)
    (hw : covers w p) (hn : w ≠ 0) : ‖z-w‖ < ‖w‖ := by
  have h : dist (z / (exp p.1:ℂ)) (w / (exp p.1:ℂ)) < 1 :=
    (dist_triangle_right _ _ p.2).trans_lt (by linarith [hz.2,hw.2])
  rw [dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),div_lt_one (exp_pos _),← hw.1] at h
  exact h.trans_le ((exp_le_exp.mpr (Int.floor_le _)).trans_eq (exp_log (norm_pos_iff.mpr hn)))

private theorem annuli :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ T : Finset (ℤ × ℂ), (T.card:ℝ) ≤ C * L ∧
      ∀ z : ℂ, z ≠ 0 → |log ‖z‖| ≤ L → ∃ p ∈ T, covers z p := by
  obtain ⟨V,_,hv,hc⟩ := (isCompact_closedBall (0:ℂ) (exp 1)).finite_cover_balls
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨4*(hv.toFinset.card+1),by positivity,fun L hl =>
    ⟨Icc ⌊-L⌋ ⌊L⌋ ×ˢ hv.toFinset,?_,?_⟩⟩
  · rw [card_product,Int.card_Icc,Nat.cast_mul,← Int.cast_natCast,Int.toNat_of_nonneg (by
      have := Int.floor_mono (by linarith : -L ≤ L)
      omega)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (by linarith [Int.floor_le L,Int.lt_floor_add_one (-L)] :
        (⌊L⌋:ℝ)+1-⌊-L⌋ ≤ 4*L) (Nat.cast_nonneg (α := ℝ) hv.toFinset.card)]
  intro z hn hz
  let k := ⌊log ‖z‖⌋
  have hm : z / (exp k:ℂ) ∈ Metric.closedBall (0:ℂ) (exp 1) := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),div_le_iff₀ (exp_pos _),← exp_add,← log_le_iff_le_exp
        (norm_pos_iff.mpr hn),add_comm]
    exact (Int.lt_floor_add_one _).le
  obtain ⟨c,hc'⟩ := Set.mem_iUnion.mp (hc hm)
  obtain ⟨hcv,hc''⟩ := Set.mem_iUnion.mp hc'
  exact ⟨(k,c),mem_product.mpr ⟨mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp hz).1,
    Int.floor_mono (abs_le.mp hz).2⟩,hv.mem_toFinset.mpr hcv⟩,rfl,hc''⟩

theorem slow_power (D : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ A*n ∧ (A*n)^D ≤ exp (ε*n) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hA
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually
    (isLittleO_log_id_atTop.bound (show 0 < ε/((D+1)*A) by positivity))] with n hn h
  change 1 ≤ A*n at hn
  change ‖log (A*n)‖ ≤ _ * ‖A*n‖ at h
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hn),Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < A*n)] at h
  refine ⟨hn,?_⟩
  rw [← log_le_iff_le_exp (pow_pos (by linarith) _),log_pow]
  refine (mul_le_mul_of_nonneg_right (by linarith : (D:ℝ) ≤ D+1) (log_nonneg hn)).trans
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  field_simp

theorem select_annuli (D : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ D →
    ∀ (S : Finset ℕ) (z : ℕ → ι → ℂ),
      (∀ i ∈ S, ∀ k, z i k ≠ 0 ∧ |log ‖z i k‖| ≤ A*n) →
      ∃ U ⊆ S, (S.card:ℝ) ≤ U.card * exp (ε*n) ∧
        ∀ i ∈ U, ∀ j ∈ U, ∀ k, ‖z i k-z j k‖ < ‖z j k‖ := by
  obtain ⟨C,hC,h⟩ := annuli
  filter_upwards [slow_power D (mul_pos hC hA) hε,slow_power D hA hε] with n hn hm
  intro ι _ hd S z hz
  obtain ⟨T,ht,hcov⟩ := h (A*n) hm.1
  let V := Fintype.piFinset fun _ : ι => T
  have hv : (V.card:ℝ) ≤ exp (ε*n) := by
    rw [show V.card = T.card ^ Fintype.card ι by simp [V,Fintype.card_piFinset],Nat.cast_pow]
    rw [← mul_assoc] at ht
    exact (pow_le_pow_left₀ (by positivity) ht _).trans
      ((pow_le_pow_right₀ hn.1 hd).trans hn.2)
  have hp (i) (hi : i ∈ S) : ∃ f ∈ V, ∀ k, covers (z i k) (f k) := by
    choose f hf hc using fun k => hcov (z i k) (hz i hi k).1 (hz i hi k).2
    exact ⟨f,Fintype.mem_piFinset.mpr hf,hc⟩
  obtain ⟨U,hu,hsize,he⟩ := large_fiber hp
  refine ⟨U,hu,?_,?_⟩
  · exact (show (S.card:ℝ) ≤ U.card * (V.card:ℝ) by exact_mod_cast hsize).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  intro i hi j hj k
  obtain ⟨_,_,h₁,h₂⟩ := he i hi j hj
  exact close (h₁ k) (h₂ k) (hz j (hu hj) k).1

end

/-! ## Coding products in number fields of bounded degree -/
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {L : ℝ}

private theorem conjugate_bounds (hd : Module.finrank ℚ K ≤ D) (hl : 0 ≤ L)
    {a : 𝓞 K} (ha : a ≠ 0) (hh : house (a:K) ≤ exp L) (σ : K →+* ℂ) :
    ((Algebra.norm ℤ a).natAbs:ℝ) ≤ exp (((D:ℝ)+1)*L) ∧
      -(D*L) ≤ log ‖σ (a:K)‖ ∧ log ‖σ (a:K)‖ ≤ L := by
  have he : 1 ≤ exp L := one_le_exp hl
  have hp : 0 < ‖σ (a:K)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha))
  have h₁ := (norm_embedding_le_house (a:K) σ).trans hh
  have h₂ : ((Algebra.norm ℤ a).natAbs:ℝ) ≤ ‖σ (a:K)‖ * exp L ^ D := by
    have h := norm_norm_le_norm_mul_house_pow (a:K) σ
    rw [← Algebra.coe_norm_int,← Rat.norm_cast_real,Rat.cast_intCast,Real.norm_eq_abs] at h
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact h.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (house_nonneg _) hh _).trans
      (pow_le_pow_right₀ he ((Nat.sub_le _ 1).trans hd))) hp.le)
  rw [← exp_natCast_mul] at h₂
  refine ⟨h₂.trans ?_,?_,(log_le_iff_le_exp hp).mpr h₁⟩
  · rw [add_mul,one_mul,add_comm,exp_add]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  · have h : (1:ℝ) ≤ (Algebra.norm ℤ a).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr ha)
    have hv := log_nonneg (h.trans h₂)
    rw [log_mul hp.ne' (exp_pos _).ne',log_exp] at hv
    linarith

private theorem separate {x y : K}
    (hc : ∀ σ : K →+* ℂ, ‖σ y - σ x‖ < ‖σ x‖)
    (t : 𝓞 K) (he : y = x * (t:K)) : x = y := by
  suffices t = 1 by simp [he,this]
  by_contra ht
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm (sub_ne_zero.mpr ht)
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub,map_one,map_sub,map_one] at hσ
  have h := hc σ
  rw [he,map_mul,← mul_sub_one,norm_mul] at h
  exact h.not_ge (le_mul_of_one_le_right (norm_nonneg _) hσ)

/-- An algebraic model can use a different field at each scale. -/
structure Model (S : Finset ℕ) (L : ℝ) (a b : ℕ → 𝓞 K) : Prop where
  nz : ∀ i ∈ S, a i ≠ 0 ∧ b i ≠ 0
  size : ∀ i ∈ S, house (a i:K) ≤ exp L ∧ house (b i:K) ≤ exp L
  inj : Set.InjOn (fun i => (a i:K) / (b i:K)) S

variable {S : Finset ℕ} {a b : ℕ → 𝓞 K}

private theorem Model.bounds (m : Model S L a b) (hd : Module.finrank ℚ K ≤ D) (hl : 0 ≤ L)
    {i} (hi : i ∈ S) (σ : K →+* ℂ) :
    let z := σ ((a i:K) / (b i:K))
    ((Algebra.norm ℤ (a i)).natAbs:ℝ) * (Algebra.norm ℤ (b i)).natAbs ≤ exp (2*(D+1)*L) ∧
    z ≠ 0 ∧ |log ‖z‖| ≤ (D+1)*L := by
  obtain ⟨h₁,h₃,h₅⟩ := conjugate_bounds hd hl (m.nz _ hi).1 (m.size _ hi).1 σ
  obtain ⟨h₂,h₄,h₆⟩ := conjugate_bounds hd hl (m.nz _ hi).2 (m.size _ hi).2 σ
  have hn {x : 𝓞 K} (hx : x ≠ 0) : σ (x:K) ≠ 0 :=
    (map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)
  have ha := hn (m.nz _ hi).1
  have hb := hn (m.nz _ hi).2
  simp only [map_div₀,norm_div]
  refine ⟨?_,div_ne_zero ha hb,?_⟩
  · rw [mul_assoc,two_mul,exp_add]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem Model.distinct (m : Model S L a b) {U : Finset ℕ} (hu : U ⊆ S)
    (hc : ∀ i ∈ U, ∀ j ∈ U, ∀ σ : K →+* ℂ,
      ‖σ ((a i:K)/(b i:K)) - σ ((a j:K)/(b j:K))‖ < ‖σ ((a j:K)/(b j:K))‖) :
    Set.InjOn (idealCode S a b) U := by
  intro i hi j hj he
  obtain ⟨t,ht⟩ := (idealCode_eq (hu hi) (hu hj) m.nz he).dvd
  apply m.inj (hu hi) (hu hj)
  refine separate (hc j hj i hi) t ?_
  have hh := congrArg (algebraMap (𝓞 K) K) ht
  simp only [map_mul] at hh
  have h₁ : (b i:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (m.nz i (hu hi)).2
  have h₂ : (b j:K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (m.nz j (hu hj)).2
  rw [div_mul_eq_mul_div,div_eq_div_iff h₂ h₁,mul_right_comm (a i:K)]
  exact hh

theorem field_code (D : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D →
      ∀ (S : Finset ℕ) (a b : ℕ → 𝓞 F), Model S (A*n) a b →
      ∃ U ⊆ S, (S.card:ℝ) ≤ U.card * exp (ε*n) ∧
        ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v U ∧
        (∀ i ∈ U, (boxSize (v i):ℝ) ≤ exp (ε*n)) ∧
        ∀ h : ℕ, ∀ f g : Fin h → ℕ, (∀ j, f j ∈ U) → (∀ j, g j ∈ U) →
          (∏ j, (a (f j):F) / (b (f j):F)) = ∏ j, (a (g j):F) / (b (g j):F) →
          ∀ k, ∑ j, v (f j) k = ∑ j, v (g j) k := by
  filter_upwards [select_annuli D (show 0 < ((D:ℝ)+1)*A by positivity) hε,
    idealCode_size D (show 0 < 2*((D:ℝ)+1)*A by positivity) hε] with n hu hw
  intro F _ _ hd S a b m
  have hb := fun i hi => m.bounds hd (by positivity) (i := i) hi
  obtain ⟨U,hU,hsize,hc⟩ := hu (F →+* ℂ) (by rwa [Embeddings.card]) S
    (fun i σ => σ ((a i:F)/(b i:F))) (fun i hi σ => by rw [mul_assoc]; exact (hb i hi σ).2)
  let e := (Fintype.equivFin ↥(primeList S a b)).symm
  refine ⟨U,hU,hsize,_,fun i j => idealCode S a b i (e j),?_,?_,?_⟩
  · intro i hi j hj he
    apply m.distinct hU hc hi hj
    exact funext (e.surjective.forall.mpr (congrFun he))
  · intro i hi
    have he : boxSize (fun j => idealCode S a b i (e j)) = boxSize (idealCode S a b i) :=
      Fintype.prod_equiv e _ _ fun _ => rfl
    rw [he]
    apply hw F hd S a b i (hU hi) (m.nz _ (hU hi)).1 (m.nz _ (hU hi)).2
    rw [mul_assoc _ A]
    exact (hb i (hU hi) (Classical.arbitrary _)).1
  intro h f g hf hg he j
  refine idealCode_sum m.nz (fun k => hU (hf k)) (fun k => hU (hg k)) ?_ (e j)
  have hn {u : Fin h → ℕ} (hu : ∀ k, u k ∈ U) : (∏ k, (b (u k):F)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => RingOfIntegers.coe_ne_zero_iff.mpr (m.nz _ (hU (hu k))).2
  rw [prod_div_distrib,prod_div_distrib,div_eq_div_iff (hn hf) (hn hg)] at he
  apply RingOfIntegers.coe_injective
  rw [map_mul,map_mul,map_prod,map_prod,map_prod,map_prod]
  exact he

end Erdos125
