module

public import Solution.Perturbation
public import Solution.Valuations
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # From an algebraic curve to integer vectors -/

@[expose] public section
noncomputable section
namespace Erdos125

/-! ## Integer vectors for a real point on an algebraic curve -/
open Elimination IntermediateField Polynomial Real Finset
open scoped Classical

variable {r D M : ℕ} {S : Finset ℕ} {t : ℝ}

private theorem transfer_parameter {E : Type} [Field E] [CharZero E]
    (f : E →ₐ[ℚ] ℝ) (s u : E) (h : Parametric (f s) (f u) M) :
    Parametric s u M := by
  obtain ⟨p,hp,hd,he⟩ := h
  refine ⟨p,hp,hd,f.injective ?_⟩
  rw [map_zero,hom_eval₂]
  rw [aeval_algHom] at he
  exact he

private theorem field_rank {K : IntermediateField ℚ ℝ} (E : IntermediateField K ℝ)
    (s : E) (he : ℚ⟮(s:ℝ)⟯ = K) :
    Module.finrank ℚ⟮s⟯ E = Module.finrank K E := by
  let f := E.val.restrictScalars ℚ
  have h : ℚ⟮s⟯.map f = K := by rw [adjoin_map,Set.image_singleton]; exact he
  let e := (ℚ⟮s⟯.equivMap f).trans (equivOfEq h)
  exact Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl E)
    (RingHom.ext fun _ => rfl)

theorem curve_vectors (ht : Transcendental ℚ t) (x : Fin r → ℝ)
    (hd : ∀ w : Fin r → ℤ, ∃ p : ℚ⟮t⟯[X], p ≠ 0 ∧ p.natDegree ≤ D ∧
      aeval (∑ i, (w i:ℝ)*x i) p = 0)
    (A B : ℕ → Form r) (u : ℕ → ℝ)
    (hu : ∀ i ∈ S, value x (B i) / value x (A i) = u i ∧ u i ≠ 0 ∧ Parametric t (u i) M)
    (hi : ∀ i ∈ S, ∀ j ∈ S, i < j → Transcendental ℚ (u i/u j)) :
    ∃ k : ℕ, ∃ v : ℕ → Fin k → ℤ, Set.InjOn v S ∧
      (∀ i ∈ S, (boxSize (v i):ℝ) ≤ exp (↑(4*D*M:ℕ))) ∧
      ∀ h : ℕ, ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
        (∏ j, u (f j)) = ∏ j, u (g j) → ∀ p, ∑ j, v (f j) p = ∑ j, v (g j) p := by
  let K := ℚ⟮t⟯
  let E := adjoin K (Set.range x)
  obtain ⟨hfin,hdeg⟩ := linear_degree x hd
  let s : E := algebraMap K E ⟨t,mem_adjoin_simple_self _ _⟩
  let φ : E →ₐ[ℚ] ℝ := E.val.restrictScalars ℚ
  have hr := field_rank E s rfl
  let : FiniteDimensional ℚ⟮s⟯ E :=
    Module.finite_of_finrank_pos (hr.symm ▸ (Module.finrank_pos (R := K) (M := E)))
  let y := fun i => (⟨x i,subset_adjoin K _ (Set.mem_range_self i)⟩ : E)
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom E) y
  have he (P : Form r) : φ (ev P) = value x P := by
    induction P using MvPolynomial.induction_on with
    | C z => simp [ev,value]
    | add P Q h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add]
    | mul_X P i h => rw [map_mul,map_mul,h,map_mul,value_X]; simp [ev,y,φ]
  let v := fun i => ev (B i) / ev (A i)
  have hv (i) (h : i ∈ S) : φ (v i) = u i := by
    unfold v
    rw [map_div₀,he,he,(hu i h).1]
  have hv' (i) (h : i ∈ S) : v i ≠ 0 ∧ Parametric s (v i) M := by
    obtain ⟨_,hn,hp⟩ := hu i h
    rw [← hv _ h] at hn hp
    exact ⟨fun e => hn (by rw [e,map_zero]),transfer_parameter φ s _ hp⟩
  have hinj (i) (h : i ∈ S) (j) (h' : j ∈ S) (hne : i ≠ j) :
      Transcendental ℚ (v i/v j) := by
    intro hq
    have h₁ := hq.algHom φ
    rw [map_div₀,hv i h,hv j h'] at h₁
    rcases hne.lt_or_gt with e|e
    · exact hi i h j h' e h₁
    exact hi j h' i h e (by simpa using IsAlgebraic.inv_iff.mpr h₁)
  have ht' : Transcendental ℚ s := fun h => ht (h.algHom φ)
  obtain ⟨k,c,hc,hw,hs⟩ := two_charts ht' hv' hinj
  refine ⟨k,c,hc,fun i h => (hw i h).trans ?_,?_⟩
  · rw [hr]
    gcongr
  intro h f g hf hg he
  apply hs h f g hf hg
  apply φ.injective
  rw [map_prod,map_prod]
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hv _ (hf _),hv _ (hg _)] using he

end Erdos125

namespace Erdos125.Elimination
open Finset Filter

/-! ## The degree bound at a fixed tilt -/

section
open Polynomial
open scoped Classical

variable {r d : ℕ} {F : Form r} {p x : Fin r → ℝ} {H : ℝ}

private theorem bounded (P : Form r) (h : P.totalDegree ≤ d) :
    ∃ C : ℝ, Small d C P := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun a : ↥P.support => |(P.coeff a.val:ℝ)|)
  refine ⟨max B 1,h,fun a => ?_⟩
  by_cases ha : a ∈ P.support
  · exact (hB ⟨⟨a,ha⟩,rfl⟩).trans (le_max_left _ _)
  simp [MvPolynomial.notMem_support_iff.mp ha]

theorem LimitPoint.linear (hw : LimitPoint d F p x) (hd : 1 ≤ d)
    (hf : ∀ i, Small d H (MvPolynomial.pderiv i F)) (K : IntermediateField ℚ ℝ)
    (hp : ∀ i, p i ∈ K) (v : Fin r → ℤ) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree ≤ size r d ∧ aeval (∑ i, (v i:ℝ)*x i) P = 0 := by
  let B : Form r := ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i
  have hB : B.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,zero_add]
    exact hd
  obtain ⟨C,hC⟩ := bounded B hB
  let L := max 1 (max H C)
  have hl : 1 ≤ L := le_max_left _ _
  have ha : Small d L (1 : Form r) := by
    simpa using (small_const (z := 1) (r := r) (A := 1) (by norm_num)).weaken (Nat.zero_le d) hl
  obtain ⟨P,hcert,hbox⟩ := certificate hl
    (fun i => (hf i).weaken le_rfl ((le_max_left ..).trans (le_max_right 1 _))) ha
    (hC.weaken le_rfl ((le_max_right ..).trans (le_max_right 1 _)))
  let f := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (⟨p i,hp i⟩ : K))
  let g := algebraMap K ℝ
  have hg : g.comp f = value p := by
    ext i
    · simp [g,f]
    rw [RingHom.comp_apply,value_X]
    exact congrArg g (MvPolynomial.eval₂_X (Int.castRingHom K) (fun j => (⟨p j,hp j⟩ : K)) i)
  refine ⟨_,hcert.nonzero f g hg,?_,?_⟩
  · rw [trailingCoeff,coeff_map,coe_mapRingHom]
    exact natDegree_map_le.trans (hbox _).1
  have h := hcert.root f g hg hw (by simp)
  have he : value x B = ∑ i, (v i:ℝ)*x i := by
    simp only [B,map_sum,map_mul,value_X]
    simp
  rw [he,map_one,div_one] at h
  exact h

end

/-! ## Fixing one rational endpoint

A high quotient cannot kill every coefficient when the test is
expanded in the tilt variables. Thus a single rational point can
avoid all forbidden evaluations simultaneously.
-/

section
open Polynomial
open scoped Classical

variable {r : ℕ}

abbrev Test (r : ℕ) := (Form r)[X]
abbrev RationalForm (r : ℕ) := MvPolynomial (Fin r) ℚ

def rational (a : Fin r → ℚ) := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) a

def accepts (P : Test r) (a : Fin r → ℚ) (q : ℚ) :=
  eval₂ (rational a) q P ≠ 0

private def subs (P : Test r) (q : ℚ) : RationalForm r :=
  eval₂ (MvPolynomial.map (Int.castRingHom ℚ)) (MvPolynomial.C q) P

private theorem eval_subs (P : Test r) (q : ℚ) (a : Fin r → ℚ) :
    MvPolynomial.eval a (subs P q) = eval₂ (rational a) q P := by
  unfold subs
  rw [hom_eval₂,MvPolynomial.eval_C]
  congr 1
  exact RingHom.ext (MvPolynomial.eval_map _ _)

private def extract (P : Test r) (m : Powers r) : ℤ[X] :=
  ∑ i ∈ range (P.natDegree + 1), C ((P.coeff i).coeff m) * X^i

private theorem extract_coeff (P : Test r) (m : Powers r) (j : ℕ) :
    (extract P m).coeff j = (P.coeff j).coeff m := by
  simp only [extract,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  next h => rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]; simp

private theorem subs_coeff (P : Test r) (m : Powers r) (q : ℚ) :
    (subs P q).coeff m = aeval q (extract P m) := by
  rw [subs,eval₂_eq_sum_range,MvPolynomial.coeff_sum,extract,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.C_pow,mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  simp [mul_comm]

theorem high_accepts {P : Test r} {H : ℝ} {q : ℚ} (hp : P ≠ 0)
    (hh : ∀ j m, |((P.coeff j).coeff m:ℝ)| ≤ H)
    (hq : ∀ p : ℤ[X], p ≠ 0 → (∀ k, |(p.coeff k:ℝ)| ≤ H) → aeval q p ≠ 0) :
    ∃ G : RationalForm r, G ≠ 0 ∧ ∀ a, MvPolynomial.eval a G ≠ 0 → accepts P a q := by
  refine ⟨subs P q,?_,fun a h => by rw [eval_subs] at h; exact h⟩
  intro h
  apply hp
  ext j m
  have he := subs_coeff P m q
  rw [h,AddMonoidAlgebra.coeff_zero] at he
  have hz : extract P m = 0 := by
    by_contra hn
    exact hq _ hn (fun k => by rw [extract_coeff]; exact hh k m) he.symm
  rw [← extract_coeff,hz]
  simp

theorem avoid_tests {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → Test r) (hp : ∀ i, P i ≠ 0) (U : κ → (Fin r → ℚ) → Prop)
    (hu : ∀ j, ∃ G : RationalForm r, G ≠ 0 ∧ ∀ a, MvPolynomial.eval a G ≠ 0 → U j a) :
    ∃ a : Fin r → ℚ, (∀ i, (P i).map (rational a) ≠ 0) ∧ ∀ j, U j a := by
  choose G hg hu using hu
  let F := fun i => MvPolynomial.map (Int.castRingHom ℚ) (P i).leadingCoeff
  have hf (i) : F i ≠ 0 := by
    have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ hi)).mpr (leadingCoeff_ne_zero.mpr (hp i))
  obtain ⟨a,ha⟩ : ∃ a, MvPolynomial.eval a ((∏ i, F i) * (∏ j, G j)) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hf i) (prod_ne_zero_iff.mpr fun j _ => hg j)
      (MvPolynomial.funext fun a => (h a).trans (map_zero _).symm)
  rw [map_mul,map_prod,map_prod,mul_ne_zero_iff,prod_ne_zero_iff,prod_ne_zero_iff] at ha
  refine ⟨a,fun i h => ?_,fun j => hu j a (ha.2 _ (mem_univ _))⟩
  have he := congrArg (fun p : ℚ[X] => p.coeff (P i).natDegree) h
  simp only [coeff_map,coeff_zero] at he
  apply ha.1 i (mem_univ _)
  unfold F
  rw [MvPolynomial.eval_map]
  exact he

end

/-! ## Specialization on a rational line -/
open IntermediateField Polynomial Topology
open scoped Classical

variable {r : ℕ} {a b : Fin r → ℚ} {t z : ℝ} {P : Test r}

def point (a b : Fin r → ℚ) (t : ℝ) (i : Fin r) := (a i:ℝ) + b i*t

theorem line_meets {U : Set (Fin r → ℝ)} {y : Fin r → ℝ} (hu : U ∈ 𝓝 y) (a : Fin r → ℚ) :
    ∃ (b : Fin r → ℚ) (t : ℝ), Transcendental ℚ t ∧ point a b t ∈ U := by
  obtain ⟨t,ht⟩ : ∃ t : ℝ, Transcendental ℚ t := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact (Algebraic.countable ℚ ℝ).mono fun x _ => by simpa [Transcendental] using h x
  let f := fun b : Fin r → ℝ => fun i => (a i:ℝ) + b i*t
  let u := fun i => (y i - a i)/t
  have hf : Continuous f := by unfold f; fun_prop
  have he : f u = y := by ext i; simp [f,u,div_mul_cancel₀ _ ht.ne_zero]
  have hm : f ⁻¹' U ∈ 𝓝 u := (hf.tendsto u) (he.symm ▸ hu)
  obtain ⟨V,hv,ho,hV⟩ := mem_nhds_iff.mp hm
  have hd : DenseRange (Pi.map (fun _ : Fin r => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨b,hb⟩ := hd.exists_mem_open ho ⟨u,hV⟩
  exact ⟨b,t,ht,hv hb⟩

private def line (K : Type) [Field K] [CharZero K] (a b : Fin r → ℚ) : Form r →+* K[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => C (a i:K) + C (b i:K)*X

private theorem along (K : Type) [Field K] [CharZero K] [Algebra K ℝ] (a b : Fin r → ℚ) (t : ℝ) :
    (aeval t).toRingHom.comp (line K a b) = value (point a b t) := by
  ext i
  · simp [line]
  simp [line,MvPolynomial.eval₂Hom_X',point]

private theorem line_deg (a b : Fin r → ℚ) (F : Form r) :
    (line ℚ a b F).natDegree ≤ F.totalDegree := by
  change (MvPolynomial.eval₂ (Int.castRingHom ℚ[X]) (fun i => C (a i:ℚ) + C (b i:ℚ)*X) F).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [Int.coe_castRingHom,← map_intCast (C : ℚ →+* ℚ[X])]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  apply le_trans _ (MvPolynomial.le_totalDegree hm)
  change _ ≤ Finsupp.degree m
  rw [Finsupp.degree_eq_sum]
  refine sum_le_sum (fun i _ => natDegree_pow_le.trans ?_)
  refine (Nat.mul_le_mul_left _ ((natDegree_add_le _ _).trans (max_le ?_ ?_))).trans_eq
    (Nat.mul_one _)
  · simp
  exact (natDegree_C_mul_le _ _).trans natDegree_X.le

theorem line_parametric {D : ℕ} (hp : P.map (rational a) ≠ 0)
    (hd : ∀ j, (P.coeff j).totalDegree ≤ D)
    (he : eval₂ (value (point a b t)) z P = 0) : Parametric t z D := by
  refine ⟨P.map (line ℚ a b),fun h => hp ?_,fun j => ?_,?_⟩
  · have h₀ : (evalRingHom (0:ℚ)).comp (line ℚ a b) = rational a := by
      ext i <;> simp [line,rational,MvPolynomial.eval₂Hom_X']
    rw [← h₀,← Polynomial.map_map,h,Polynomial.map_zero]
  · rw [coeff_map]
    exact (line_deg a b _).trans (hd j)
  rw [eval₂_map,along]
  exact he

theorem line_transcendental (ht : Transcendental ℚ t)
    (hn : eval₂ (value (fun i => (a i:ℝ))) z P ≠ 0)
    (he : eval₂ (value (point a b t)) z P = 0) : Transcendental ℚ z := by
  intro hz
  let K := ℚ⟮z⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hz.isIntegral
  let u : K := ⟨z,mem_adjoin_simple_self _ _⟩
  let Q := eval₂ (line K a b) (C u) P
  have h (s : ℝ) : aeval s Q = eval₂ (value (point a b s)) z P := by
    change (aeval s).toRingHom _ = _
    rw [show Q = _ from rfl,hom_eval₂,along]
    simp [u,K]
  have h₀ : Q ≠ 0 := by
    intro hq
    apply hn
    have hh := (h 0).symm
    rw [hq,map_zero] at hh
    rwa [show point a b 0 = (fun i => (a i:ℝ)) by ext; simp [point]] at hh
  exact ht.extendScalars K ⟨Q,h₀,(h t).trans he⟩

end Erdos125.Elimination
