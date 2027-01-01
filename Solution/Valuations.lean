module

public import Solution.NumberFields
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Orders on two affine charts -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real

/-! ## Orders over the polynomial ring

The norm of a proper nonzero prime ideal contributes at least one
degree. Count orders before specializing any functions to real values.
-/

section
open Polynomial UniqueFactorizationMonoid
open scoped Classical

variable {A : Type} [CommRing A] [IsDedekindDomain A]
  [Algebra ℚ[X] A] [Module.Finite ℚ[X] A] [Module.IsTorsionFree ℚ[X] A]

private def principal : ℚ[X] →* Ideal ℚ[X] where
  toFun p := Ideal.span {p}
  map_one' := Ideal.span_singleton_one.trans Ideal.one_eq_top.symm
  map_mul' _ _ := (Ideal.span_singleton_mul_span_singleton ..).symm

private def generator (p : Ideal A) :=
  Submodule.IsPrincipal.generator (Ideal.relNorm ℚ[X] p)

private theorem generator_spec (p : Ideal A) :
    principal (generator p) = Ideal.relNorm ℚ[X] p := Ideal.span_singleton_generator _

private theorem degree_pos {p : Ideal A} (hp : Prime p) : 0 < (generator p).natDegree := by
  have ht : Ideal.span {generator p} = Ideal.relNorm ℚ[X] p := generator_spec p
  have hn : generator p ≠ 0 := by
    intro hz
    rw [Ideal.span_singleton_eq_bot.mpr hz] at ht
    exact hp.ne_zero (Ideal.relNorm_eq_bot_iff.mp ht.symm)
  by_contra! h
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have h₀ : (generator p).coeff 0 ≠ 0 := by
    intro hz
    exact hn (he.trans (by rw [hz,map_zero]))
  have hu : IsUnit (generator p) := he.symm ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr h₀)
  apply hp.not_isUnit
  rw [Ideal.isUnit_iff,← Ideal.comap_eq_top_iff (f := algebraMap ℚ[X] A)]
  exact top_unique ((Ideal.span_singleton_eq_top.mpr hu).symm.le.trans
    (ht.le.trans (Ideal.relNorm_le_comap _ _)))

theorem order_degree (P : Finset (Ideal A)) {a : ℚ[X]} (ha : a ≠ 0) :
    ∑ p ∈ P, orders (algebraMap ℚ[X] A a) p ≤ Module.finrank ℚ[X] A * a.natDegree := by
  let x := algebraMap ℚ[X] A a
  have hx : x ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ[X] A)).mpr ha
  let T := (orders x).support
  have hpos (p) (hp : p ∈ T) : 0 < (generator p).natDegree :=
    degree_pos (prime_of_normalized_factor p (a := Ideal.span {x})
      (by simpa only [T,orders,support_factorization,Multiset.mem_toFinset] using hp))
  have eq : principal (∏ p ∈ T, generator p ^ orders x p) =
      principal (a ^ Module.finrank ℚ[X] A) := by
    rw [map_prod,map_pow]
    simp_rw [map_pow,generator_spec,← map_pow,← map_prod,rebuild hx T (Subset.refl _)]
    simpa only [principal,MonoidHom.coe_mk,OneHom.coe_mk,x,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow]
      using Ideal.relNorm_algebraMap A (Ideal.span {a})
  have hu := natDegree_le_of_dvd (Ideal.span_singleton_eq_span_singleton.mp eq).dvd
    (pow_ne_zero _ ha)
  rw [natDegree_prod _ _ (fun p hp => pow_ne_zero _ (ne_zero_of_natDegree_gt (hpos p hp))),
    natDegree_pow] at hu
  simp_rw [natDegree_pow] at hu
  refine le_trans ?_ ((Finset.sum_le_sum (s := T)
    (fun p hp => Nat.le_mul_of_pos_right (orders x p) (hpos p hp))).trans hu)
  have hs : ∑ p ∈ P ∪ T, orders x p = ∑ p ∈ T, orders x p :=
    (sum_subset subset_union_right (fun _ _ h => Finsupp.notMem_support_iff.mp h)).symm
  exact (sum_le_sum_of_subset subset_union_left).trans_eq hs

end

/-! ## Coding the finite places of an algebraic function

For u choose a polynomial a with au integral and another b with b/u
integral. The two parts of the divisor are bounded by those of b and a.
-/

section
open Polynomial
open scoped Classical

variable {L A : Type} [Field L] [CommRing A] [IsDedekindDomain A]
  [Algebra A L] [IsFractionRing A L]
  {S : Finset ℕ} {u : ℕ → L} {M : ℕ}

def ChartCode (S : Finset ℕ) (u : ℕ → L) (W : ℕ) (P : L → Prop) :=
  ∃ (I : Type) (_ : Fintype I) (v : ℕ → I → ℤ),
    (∀ i ∈ S, ∀ j ∈ S, v i = v j → P (u i/u j)) ∧
    (∀ i ∈ S, (∑ p, (v i p).natAbs) ≤ W) ∧
    ∀ h : ℕ, ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
      (∏ j, u (f j)) = ∏ j, u (g j) → ∀ p, ∑ j, v (f j) p = ∑ j, v (g j) p

private theorem ratio_code {a b : ℕ → A} {W : ℕ} {P : L → Prop}
    (hp : ∀ x : A, P (algebraMap A L x))
    (h : ∀ i ∈ S, a i ≠ 0 ∧ b i ≠ 0 ∧ u i = algebraMap A L (a i) / algebraMap A L (b i))
    (hb : ∀ i ∈ S, ∀ T : Finset (Ideal A),
      ∑ p ∈ T, ((orders (a i) p:ℤ) - orders (b i) p).natAbs ≤ W) :
    ChartCode S u W P := by
  let φ := algebraMap A L
  have hn (i) (hi : i ∈ S) : a i ≠ 0 ∧ b i ≠ 0 := ⟨(h i hi).1,(h i hi).2.1⟩
  have hi : Function.Injective φ := IsFractionRing.injective A L
  have hpos (x : A) (hx : x ≠ 0) := (map_ne_zero_iff φ hi).mpr hx
  refine ⟨_,inferInstance,idealCode S a b,?_,?_,?_⟩
  · intro i hu j hv he
    obtain ⟨t,ht⟩ := (idealCode_eq hv hu hn he.symm).dvd
    have heq : u i / u j = φ t := by
      rw [(h i hu).2.2,(h j hv).2.2,div_div_div_eq,div_eq_iff
        (mul_ne_zero (hpos _ (hn i hu).2) (hpos _ (hn j hv).1)),← map_mul,ht,map_mul,
        map_mul,mul_comm (φ t),mul_comm (φ (b i))]
    rw [heq]
    exact hp _
  · intro i hu
    exact (sum_attach (primeList S a b)
      (fun p => ((orders (a i) p:ℤ)-orders (b i) p).natAbs)).le.trans (hb i hu _)
  intro k f g hf hg he p
  refine idealCode_sum hn hf hg ?_ p
  have hprod {w : Fin k → ℕ} (hw : ∀ j, w j ∈ S) :
      (∏ j, u (w j)) = φ (∏ j, a (w j)) / φ (∏ j, b (w j)) := by
    rw [map_prod,map_prod,← prod_div_distrib]
    exact prod_congr rfl fun j _ => (h _ (hw j)).2.2
  have hnz {w : Fin k → ℕ} (hw : ∀ j, w j ∈ S) : φ (∏ j, b (w j)) ≠ 0 :=
    hpos _ (prod_ne_zero_iff.mpr fun j _ => (hn _ (hw j)).2)
  rw [hprod hf,hprod hg,div_eq_div_iff (hnz hf) (hnz hg),← map_mul,← map_mul] at he
  exact hi he

section
variable [Algebra ℚ[X] A] [Module.Finite ℚ[X] A] [Module.IsTorsionFree ℚ[X] A]

private theorem budget {y w : A} {a b : ℚ[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a.natDegree ≤ M) (hb' : b.natDegree ≤ M)
    (he : y*w = algebraMap ℚ[X] A a * algebraMap ℚ[X] A b)
    (T : Finset (Ideal A)) :
    ∑ p ∈ T, ((orders y p:ℤ)-orders (algebraMap ℚ[X] A a) p).natAbs ≤
      2*Module.finrank ℚ[X] A*M := by
  have h {f : ℚ[X]} : algebraMap ℚ[X] A f ≠ 0 ↔ f ≠ 0 := map_ne_zero_iff (algebraMap ℚ[X] A) (FaithfulSMul.algebraMap_injective _ _)
  have hn : y*w ≠ 0 := by rw [he]; exact mul_ne_zero (h.mpr ha) (h.mpr hb)
  have eq := congrArg orders he
  rw [orders_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    orders_mul (h.mpr ha) (h.mpr hb)] at eq
  have h₁ := (order_degree T ha).trans (Nat.mul_le_mul_left _ ha')
  have h₂ := (order_degree T hb).trans (Nat.mul_le_mul_left _ hb')
  rw [two_mul,add_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hh := DFunLike.congr_fun eq p
  rw [add_apply,add_apply] at hh
  omega

end
def Parametric (t x : L) (M : ℕ) [Algebra ℚ L] :=
  ∃ p : ℚ[X][X], p ≠ 0 ∧ (∀ j, (p.coeff j).natDegree ≤ M) ∧
    eval₂ (aeval t).toRingHom x p = 0

private theorem coefficients [Algebra ℚ L] {t x : L} (h : Parametric t x M)
    (hx : x ≠ 0) [Algebra ℚ[X] L] (he : algebraMap ℚ[X] L = (aeval t).toRingHom) :
    ∃ a b : ℚ[X], a ≠ 0 ∧ b ≠ 0 ∧ a.natDegree ≤ M ∧ b.natDegree ≤ M ∧
      IsIntegral ℚ[X] (algebraMap ℚ[X] L a * x) ∧ IsIntegral ℚ[X] (algebraMap ℚ[X] L b / x) := by
  obtain ⟨p,hp,hd,hr⟩ := h
  rw [← he] at hr
  let := invertibleOfNonzero hx
  have hi := (eval₂_reverse_eq_zero_iff _ _ _).mpr hr
  rw [invOf_eq_inv] at hi
  refine ⟨p.leadingCoeff,p.reverse.leadingCoeff,leadingCoeff_ne_zero.mpr hp,
    leadingCoeff_ne_zero.mpr (mt reverse_eq_zero.mp hp),hd _,?_,
    RingHom.isIntegralElem_leadingCoeff_mul _ _ _ hr,?_⟩
  · rw [leadingCoeff,coeff_reverse]
    exact hd _
  rw [div_eq_mul_inv]
  exact RingHom.isIntegralElem_leadingCoeff_mul _ _ _ hi

private theorem chart_field [Algebra ℚ L] (F : Type) [Field F] [Algebra ℚ[X] F]
    [IsFractionRing ℚ[X] F] [Algebra F L] [Algebra ℚ[X] L] [IsScalarTower ℚ[X] F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (t : L)
    (he : algebraMap ℚ[X] L = (aeval t).toRingHom)
    (hu : ∀ i ∈ S, u i ≠ 0 ∧ Parametric t (u i) M) :
    ChartCode S u (2*Module.finrank F L*M) (IsIntegral ℚ[X]) := by
  let B := integralClosure ℚ[X] L
  let : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension F L
  let : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain ℚ[X] F L B
  let : IsNoetherian ℚ[X] B := IsIntegralClosure.isNoetherian ℚ[X] F L B
  let : Module.Finite ℚ[X] B := inferInstance
  have hi : Function.Injective (algebraMap ℚ[X] L) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective ℚ[X] F)
  let : FaithfulSMul ℚ[X] L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let : Module.IsTorsionFree ℚ[X] B := Module.IsTorsionFree.of_faithfulSMul _ _ L
  let φ := algebraMap B L
  let ψ := algebraMap ℚ[X] B
  have tower (a) : φ (ψ a) = algebraMap ℚ[X] L a :=
    (IsScalarTower.algebraMap_apply ℚ[X] B L a).symm
  have rep (i) (h : i ∈ S) :
      ∃ y z : B, (y ≠ 0 ∧ z ≠ 0 ∧ u i = φ y / φ z) ∧
        ∀ T : Finset (Ideal B), ∑ p ∈ T, ((orders y p:ℤ)-orders z p).natAbs ≤
          2*Module.finrank ℚ[X] B*M := by
    obtain ⟨hx,hx'⟩ := hu i h
    obtain ⟨a,b,ha,hb,h₁,h₂,h₃,h₄⟩ := coefficients hx' hx he
    let y : B := ⟨_,h₃⟩
    let w : B := ⟨_,h₄⟩
    have hy : φ y = algebraMap ℚ[X] L a * u i := rfl
    have hw : φ w = algebraMap ℚ[X] L b / u i := rfl
    have hz := (map_ne_zero_iff _ hi).mpr ha
    have eq : y*w = ψ a * ψ b := by
      apply IsFractionRing.injective B L
      rw [map_mul,map_mul,hy,hw,tower,tower]
      field_simp
    refine ⟨y,ψ a,⟨?_,?_,?_⟩,budget ha hb h₁ h₂ eq⟩
    · exact fun h => mul_ne_zero hz hx (hy.symm.trans (by rw [h,map_zero]))
    · exact fun h => hz ((tower a).symm.trans (by rw [h,map_zero]))
    rw [hy,tower,mul_div_cancel_left₀ _ hz]
  choose! a b hab hcost using rep
  rw [IsFractionRing.finrank_eq ℚ[X] F B L]
  exact ratio_code (fun y => y.property) hab hcost

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

theorem chart_code [CharZero L] {t : L} (ht : Transcendental ℚ t)
    [FiniteDimensional ℚ⟮t⟯ L] (hu : ∀ i ∈ S, u i ≠ 0 ∧ Parametric t (u i) M) :
    ChartCode S u (2*Module.finrank ℚ⟮t⟯ L*M)
      (IsIntegral (Algebra.adjoin ℚ ({t} : Set L))) := by
  let B := Algebra.adjoin ℚ ({t} : Set L)
  let F := ℚ⟮t⟯
  let e := (algEquivOfTranscendental ℚ t ht).toRingEquiv
  let : Algebra ℚ[X] F := ((algebraMap B F).comp e.toRingHom).toAlgebra
  let : Algebra ℚ[X] L := ((algebraMap B L).comp e.toRingHom).toAlgebra
  let : IsFractionRing ℚ[X] F := IsFractionRing.of_ringEquiv_left e (fun _ => rfl)
  let : IsScalarTower ℚ[X] F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he : algebraMap ℚ[X] L = (aeval t).toRingHom := by
    apply RingHom.ext
    intro p
    change algebraMap B L (algEquivOfTranscendental ℚ t ht p) = _
    rw [algEquivOfTranscendental_apply,← aeval_algebraMap_apply]
    rfl
  obtain ⟨I,hI,v,hv,hs,hp⟩ := chart_field F t he hu
  refine ⟨I,hI,v,fun i hi j hj h => ?_,hs,hp⟩
  exact IsIntegral.map_of_comp_eq e.toRingHom (RingHom.id L) rfl (hv i hi j hj h)

end

/-! ## The parameter and its reciprocal detect every nonconstant ratio -/

section
open Polynomial IntermediateField
open scoped Classical

variable {L : Type} [Field L] [CharZero L] {t x : L} {M : ℕ}

theorem Parametric.invert_parameter (h : Parametric t x M) (ht : t ≠ 0) :
    Parametric t⁻¹ x M := by
  obtain ⟨p,hp,hd,he⟩ := h
  let q := p.sum fun j a => monomial j (reflect M a)
  have hc (j) : q.coeff j = reflect M (p.coeff j) := by
    unfold q
    rw [coeff_sum,Polynomial.sum_def]
    by_cases hj : j ∈ p.support
    · rw [sum_eq_single_of_mem j hj]
      · simp
      intro i _ hi
      simp [coeff_monomial,Ne.symm hi]
    · rw [notMem_support_iff.mp hj,reflect_zero]
      exact sum_eq_zero fun i hi => by
        have h : i ≠ j := ne_of_mem_of_not_mem hi hj
        simp [coeff_monomial,Ne.symm h]
  refine ⟨q,?_,fun j => ?_,?_⟩
  · intro hz
    apply hp
    apply AddMonoidAlgebra.ext
    ext j : 1
    rw [coeff_zero]
    exact reflect_eq_zero_iff.mp ((hc j).symm.trans (by simp [hz]))
  · rw [hc]
    exact natDegree_reflect_le.trans (max_le le_rfl (hd j))
  let := invertibleOfNonzero ht
  apply (mul_eq_zero.mp (show eval₂ (aeval t⁻¹).toRingHom x q * t^M = 0 from ?_)).resolve_right
    (pow_ne_zero _ ht)
  rw [← he,eval₂_eq_sum (p := p)]
  unfold q
  rw [eval₂_sum,Polynomial.sum_def,Polynomial.sum_def,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [eval₂_monomial,mul_right_comm]
  have hv := eval₂_reflect_mul_pow (algebraMap ℚ L) t M (p.coeff j) (hd j)
  rw [invOf_eq_inv] at hv
  exact congrArg (· * x^j) hv

private theorem constant_quotient (h : IsIntegral (Algebra.adjoin ℚ ({t} : Set L)) x)
    (h' : IsIntegral (Algebra.adjoin ℚ ({t⁻¹} : Set L)) x) : IsAlgebraic ℚ x := by
  suffices IsIntegral ℚ x from this.isAlgebraic
  change x ∈ (integralClosure ℚ L).toSubring
  by_contra he
  obtain ⟨V,hV,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn he
  let : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
  have aux {u : L} (hu : u ∈ V) (hi : IsIntegral (Algebra.adjoin ℚ ({u} : Set L)) x) :
      x ∈ V := by
    let R := Algebra.adjoin ℚ ({u} : Set L)
    have hsub : R.toSubring ≤ V.toSubring := by
      unfold R
      rw [Algebra.adjoin_eq_ring_closure,Subring.closure_le]
      rintro _ (⟨a,rfl⟩|rfl)
      · exact hV ((integralClosure ℚ L).algebraMap_mem a)
      exact hu
    have hle : (integralClosure R L).toSubring ≤ V.toSubring :=
      Subring.integralClosure_subring_le_iff.mpr hsub
    exact hle hi
  exact hx ((V.mem_or_inv_mem t).elim (fun ht => aux ht h) (fun ht => aux ht h'))

private theorem box_sum {I : Type} [Fintype I] (v : I → ℤ) :
    (boxSize v:ℝ) ≤ exp (∑ i, ((v i).natAbs:ℝ)) := by
  rw [boxSize,Nat.cast_prod,exp_sum]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro i _
  push_cast
  exact add_one_le_exp _

theorem two_charts {S : Finset ℕ} {u : ℕ → L} (ht : Transcendental ℚ t)
    [FiniteDimensional ℚ⟮t⟯ L] (hu : ∀ i ∈ S, u i ≠ 0 ∧ Parametric t (u i) M)
    (hi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Transcendental ℚ (u i/u j)) :
    ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v S ∧
      (∀ i ∈ S, (boxSize (v i):ℝ) ≤ exp (↑(4*Module.finrank ℚ⟮t⟯ L*M:ℕ))) ∧
      ∀ h : ℕ, ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
        (∏ j, u (f j)) = ∏ j, u (g j) → ∀ p, ∑ j, v (f j) p = ∑ j, v (g j) p := by
  have sub (s : L) : ℚ⟮s⁻¹⟯ ≤ ℚ⟮s⟯ :=
    adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self _ _))
  have eq : ℚ⟮t⁻¹⟯ = ℚ⟮t⟯ := le_antisymm (sub _) (by simpa using sub t⁻¹)
  let : FiniteDimensional ℚ⟮t⁻¹⟯ L := by rw [eq]; infer_instance
  have ht' : Transcendental ℚ t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  have hn : t ≠ 0 := fun h => ht (h.symm ▸ isAlgebraic_zero)
  obtain ⟨I,_,a,ha,ha',h₁⟩ := chart_code ht hu
  obtain ⟨J,_,b,hb,hb',h₂⟩ := chart_code ht' (u := u) (S := S) (M := M)
    (fun i h => ⟨(hu i h).1,(hu i h).2.invert_parameter hn⟩)
  let e := (Fintype.equivFin (I ⊕ J)).symm
  let w := fun i => Sum.elim (a i) (b i)
  refine ⟨_,fun i j => w i (e j),?_,?_,?_⟩
  · intro i hu j hv he
    have h : w i = w j := funext (e.surjective.forall.mpr (congrFun he))
    by_contra hne
    exact hi i hu j hv hne (constant_quotient
      (ha i hu j hv (funext fun p => congrFun h (.inl p)))
      (hb i hu j hv (funext fun p => congrFun h (.inr p))))
  · intro i hu
    refine (box_sum _).trans (exp_le_exp.mpr ?_)
    rw [← Nat.cast_sum,Nat.cast_le,e.sum_comp (fun p => (w i p).natAbs),Fintype.sum_sum_type]
    have hh := hb' i hu
    rw [eq] at hh
    exact (Nat.add_le_add (ha' i hu) hh).trans_eq (by ring)
  intro h f g hf hg he p
  dsimp only
  cases e p with
  | inl j => exact h₁ h f g hf hg he j
  | inr j => exact h₂ h f g hf hg he j

end

/-! ## Bounding a field by the degrees of its linear forms

The rational coefficient vectors landing in a proper intermediate
field form a proper subspace. Choose a vector outside their finite
union and clear its denominators once.
-/
open IntermediateField Polynomial
open scoped Classical

variable {r : ℕ}

private theorem avoid {K E : Type} [Field K] [Field E] [Algebra K E] [CharZero K] [CharZero E]
    [FiniteDimensional K E] (x : Fin r → E)
    (hgen : ∀ U : IntermediateField K E, (∀ i, x i ∈ U) → U = ⊤) :
    ∃ w : Fin r → ℤ, K⟮∑ i, (w i:E)*x i⟯ = ⊤ := by
  let : Finite (IntermediateField K E) :=
    Field.finite_intermediateField_of_exists_primitive_element K E (Field.exists_primitive_element _ _)
  let J := {U : IntermediateField K E // U ≠ ⊤}
  let f : (Fin r → ℚ) →ₗ[ℚ] E := ∑ i, (LinearMap.proj i).smulRight (x i)
  let V : J → Subspace ℚ (Fin r → ℚ) := fun U =>
    (U.val.toSubalgebra.toSubmodule.restrictScalars ℚ).comap f
  have hm (U : J) (w : Fin r → ℚ) : w ∈ V U ↔ f w ∈ U.val := Iff.rfl
  have hex : ∃ v, ∀ U : J, v ∉ V U := by
    by_contra! h
    obtain ⟨U,hU⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := V)
      (Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (h v))
    apply U.property
    refine hgen U.val fun i => ?_
    have h₁ := (hm U (Pi.single i 1)).mp (by rw [hU]; trivial)
    simpa [f,LinearMap.sum_apply,Pi.single_apply,ite_smul] using h₁
  obtain ⟨v,hv⟩ := hex
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose w hw using hb
  let y := ∑ i, (w i:E)*x i
  have he : y = (b.val:E)*f v := by
    unfold y f
    rw [LinearMap.sum_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    have h : (w i:ℚ) = b.val * v i := by rw [← zsmul_eq_mul]; exact hw i
    have h' := congrArg (algebraMap ℚ E) h
    simp only [map_intCast,map_mul] at h'
    rw [LinearMap.smulRight_apply,LinearMap.proj_apply,Algebra.smul_def,h',mul_assoc]
  refine ⟨w,?_⟩
  by_contra h
  let U : J := ⟨K⟮y⟯,h⟩
  apply hv U
  rw [hm]
  have hn : (b.val:E) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have hh := U.val.div_mem (show y ∈ U.val from mem_adjoin_simple_self _ _) (U.val.intCast_mem b.val)
  rwa [he,mul_div_cancel_left₀ _ hn] at hh

theorem linear_degree {K : IntermediateField ℚ ℝ} {D : ℕ} (x : Fin r → ℝ)
    (h : ∀ w : Fin r → ℤ, ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ D ∧
      aeval (∑ i, (w i:ℝ)*x i) p = 0) :
    FiniteDimensional K (adjoin K (Set.range x)) ∧
      Module.finrank K (adjoin K (Set.range x)) ≤ D := by
  let E := adjoin K (Set.range x)
  have hfin (i) : IsIntegral K (x i) := by
    obtain ⟨p,hp,_,he⟩ := h (Pi.single i 1)
    apply IsAlgebraic.isIntegral
    exact ⟨p,hp,by simpa [Pi.single_apply,ite_mul] using he⟩
  let : FiniteDimensional K E :=
    finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact hfin i)
  let y := fun i => (⟨x i,subset_adjoin K _ (Set.mem_range_self i)⟩ : E)
  have hgen (U : IntermediateField K E) (hu : ∀ i, y i ∈ U) : U = ⊤ := by
    have hsub : E ≤ U.map E.val := adjoin_le_iff.mpr (by
      rintro _ ⟨i,rfl⟩
      exact ⟨y i,hu i,rfl⟩)
    exact top_unique fun z _ => by
      obtain ⟨v,hv,he⟩ := hsub z.property
      exact E.val.injective (show E.val v = E.val z from he) ▸ hv
  obtain ⟨w,hw⟩ := avoid y hgen
  obtain ⟨p,hp,hd,he⟩ := h w
  have hv : aeval (∑ i, (w i:E)*y i) p = 0 := by
    apply E.val.injective
    change E.val _ = E.val 0
    rw [← aeval_algHom_apply E.val,map_zero,map_sum]
    simp only [map_mul,map_intCast]
    exact he
  exact ⟨inferInstance,((Field.primitive_element_iff_minpoly_natDegree_eq K _).mp hw).symm.le.trans
    ((natDegree_le_of_dvd (minpoly.dvd K _ hv) hp).trans hd)⟩

end Erdos125
