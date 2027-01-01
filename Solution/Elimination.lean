module

public import Solution.NumberFields
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Polynomial

/-! # Polynomial elimination at a critical point -/

@[expose] public section
noncomputable section
namespace Erdos125.Elimination

/-! ## Eliminating a perturbation parameter

The diagonal uses either the test value or the perturbation parameter.
All other terms have a factor 1-t. Setting both variables to one
certifies nonvanishing even for a singular input matrix.
-/
open Polynomial Matrix Filter Topology
open scoped Classical

section
variable {R : Type} [CommRing R] (f : R →+* ℝ)

def atPairOver (t z : ℝ) : R[X][X] →+* ℝ :=
  eval₂RingHom (eval₂RingHom f z) t

private theorem pair_limit {t z : ℕ → ℝ} {w : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 w)) (P : R[X][X]) :
    Tendsto (fun i => atPairOver f (t i) (z i) P) atTop (𝓝 (atPairOver f 0 w P)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial j a =>
    change Tendsto (fun i => eval₂ (eval₂RingHom _ (z i)) (t i) (monomial j a)) _
      (𝓝 (eval₂ (eval₂RingHom _ w) 0 (monomial j a)))
    simp only [eval₂_monomial]
    exact (((a.continuous_eval₂ f).tendsto w).comp hz).mul (ht.pow j)

theorem first_coeff {t z : ℕ → ℝ} {w : ℝ} (hn : ∀ i, t i ≠ 0)
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 w)) {P : R[X][X]}
    (he : ∀ᶠ i in atTop, atPairOver f (t i) (z i) P = 0) : eval₂ f w P.trailingCoeff = 0 := by
  let k := P.natTrailingDegree
  have hd : X^k ∣ P := X_pow_dvd_iff.mpr fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨Q,hq⟩ := hd
  have hc : P.trailingCoeff = Q.coeff 0 := by
    change P.coeff k = _
    rw [hq,mul_comm,← coeff_mul_X_pow Q k 0,zero_add]
  have h : ∀ᶠ i in atTop, atPairOver f (t i) (z i) Q = 0 := by
    filter_upwards [he] with i hh
    rw [hq,map_mul,map_pow,show atPairOver f (t i) (z i) X = t i from eval₂_X _ _] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (hn i))
  have hp := tendsto_nhds_unique (pair_limit f ht hz Q)
    (show Tendsto (fun i => atPairOver f (t i) (z i) Q) atTop (𝓝 0) by
      exact tendsto_const_nhds.congr' (h.mono (fun _ hi => hi.symm)))
  change eval₂ _ (0:ℝ) Q = 0 at hp
  rw [eval₂_at_zero] at hp
  rw [hc]
  exact hp

end

abbrev atPair := atPairOver (Int.castRingHom ℝ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pencil {R : Type} [CommRing R] (low : ι → Prop) (A : Matrix ι ι R) :
    Matrix ι ι R[X][X] :=
  diagonal (fun i => if low i then C X else X) +
    (1-X : R[X][X]) • A.map (fun x => C (C x))

theorem regular (low : ι → Prop) (A : Matrix ι ι ℤ) : (pencil low A).det ≠ 0 := by
  have h : (atPair 1 1).mapMatrix (pencil low A) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,pencil,Matrix.add_apply,diagonal_apply,
      Matrix.smul_apply,smul_eq_mul,map_add,map_mul,map_sub,map_one,Matrix.one_apply]
    have hx : atPair 1 1 X = 1 := eval₂_X _ _
    have hy : atPair 1 1 (C X) = 1 := by
      change eval₂ _ _ (C X) = _
      rw [eval₂_C]
      exact eval₂_X _ _
    split_ifs <;> simp [hx,hy]
  intro he
  have hh := congrArg (atPair 1 1) he
  rw [RingHom.map_det,h,det_one,map_zero] at hh
  exact one_ne_zero hh

theorem singular (low : ι → Prop) (A : Matrix ι ι ℤ) (t z : ℝ) {v : ι → ℝ}
    (hv : v ≠ 0) (he : ∀ i,
      (if low i then z else t) * v i + (1-t) * (∑ j, (A i j:ℝ) * v j) = 0) :
    atPair t z (pencil low A).det = 0 := by
  let M := (atPair t z).mapMatrix (pencil low A)
  have hm : M = diagonal (fun i => if low i then z else t) +
      (1-t) • A.map (fun x => (x:ℝ)) := by
    ext i j
    simp only [M,RingHom.mapMatrix_apply,Matrix.map_apply,pencil,Matrix.add_apply,diagonal_apply,
      Matrix.smul_apply,smul_eq_mul,map_add,map_mul,map_sub,map_one]
    have hx : atPair t z X = t := eval₂_X _ _
    have hy : atPair t z (C X) = z := by
      change eval₂ _ _ (C X) = _
      rw [eval₂_C]
      exact eval₂_X _ _
    split_ifs <;> simp [hx,hy]
  have hh : M *ᵥ v = 0 := by
    rw [hm,add_mulVec,smul_mulVec]
    funext i
    simp only [Pi.add_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact he i
  rw [RingHom.map_det]
  by_contra h
  have hi := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
  exact hv (hi (hh.trans (mulVec_zero _).symm))

end Erdos125.Elimination

namespace Erdos125

/-! ## Uniform bounds by a universal determinant

Before inserting any integers, take the determinant with independent
variables as entries. It has only finitely many scalar coefficients.
Each is a fixed polynomial in the entries.
-/
open Real Polynomial Matrix Filter
open scoped Classical

def RootBound (D : ℕ) (H x : ℝ) :=
  ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ D ∧ (∀ j, |(p.coeff j:ℝ)| ≤ H) ∧ aeval x p = 0

namespace Elimination

theorem exp_plus {x y n : ℝ} (hn : 1 ≤ n) :
    exp (x*n) + exp (y*n) ≤ exp ((max x y + 1)*n) := by
  have h : 2 ≤ exp n := by linarith [add_one_le_exp n]
  rw [add_mul,one_mul,exp_add]
  have hp : 0 ≤ n := by linarith
  calc
    _ ≤ exp (max x y*n) + exp (max x y*n) := by gcongr <;> simp
    _ ≤ _ := by rw [← mul_two]; gcongr

variable {σ : Type}

theorem fixed_eval (A : ℝ) (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, ∀ n : ℝ, 1 ≤ n → ∀ u : σ → ℤ, (∀ i, |(u i:ℝ)| ≤ exp (A*n)) →
      |(MvPolynomial.eval u P:ℝ)| ≤ exp (B*n) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|(a:ℝ)|,fun n hn u _ => ?_⟩
    rw [MvPolynomial.eval_C]
    linarith [le_mul_of_one_le_right (abs_nonneg (a:ℝ)) hn,add_one_le_exp (|(a:ℝ)| * n)]
  | add P Q hp hq =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨C,hC⟩ := hq
    refine ⟨max B C+1,fun n hn u hu => ?_⟩
    rw [map_add,Int.cast_add]
    exact (abs_add_le _ _).trans
      ((add_le_add (hB n hn u hu) (hC n hn u hu)).trans (exp_plus hn))
  | mul_X P i hp =>
    obtain ⟨B,hB⟩ := hp
    refine ⟨B+A,fun n hn u hu => ?_⟩
    rw [map_mul,MvPolynomial.eval_X,Int.cast_mul,abs_mul,add_mul,exp_add]
    exact mul_le_mul (hB n hn u hu) (hu i) (abs_nonneg _) (exp_pos _).le

private theorem fixed_bounds (A : ℝ) (P : (MvPolynomial σ ℤ)[X][X]) :
    ∃ D : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → ∀ u : σ → ℤ,
      (∀ i, |(u i:ℝ)| ≤ exp (A*n)) → ∀ k,
      let p := (P.coeff k).map (MvPolynomial.eval u)
      p.natDegree ≤ D ∧ ∀ i, |(p.coeff i:ℝ)| ≤ exp (B*n) := by
  obtain ⟨D,hd⟩ := Finite.bddAbove_range (fun k : ↥P.support => (P.coeff k).natDegree)
  choose C hc using fun k i => fixed_eval A ((P.coeff k).coeff i)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun x : ↥P.support × Fin (D+1) => C x.1 x.2)
  refine ⟨D,max B 1,by positivity,fun n hn u hu k => ?_⟩
  by_cases hk : k ∈ P.support
  · have hd' : (P.coeff k).natDegree ≤ D := hd ⟨⟨k,hk⟩,rfl⟩
    refine ⟨natDegree_map_le.trans hd',fun i => ?_⟩
    rw [coeff_map]
    by_cases hi : i ≤ D
    · have h : C k i ≤ B := hB ⟨(⟨k,hk⟩,⟨i,by omega⟩),rfl⟩
      exact (hc k i n hn u hu).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (h.trans (le_max_left _ _)) (by linarith)))
    rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_lt (not_le.mp hi))]
    simp [le_of_lt (exp_pos _)]
  simp only [mem_support_iff,not_not] at hk
  simp [hk,le_of_lt (exp_pos _)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem evaluate_pencil (low : ι → Prop) (M : Matrix ι ι ℤ) :
    let u := MvPolynomial.eval (fun x : ι × ι => M x.1 x.2)
    (mapRingHom (mapRingHom u)) (pencil low
      (Matrix.of fun i j => MvPolynomial.X (R := ℤ) (i,j))).det = (pencil low M).det := by
  intro u
  refine (RingHom.map_det (n := ι) (R := (MvPolynomial (ι × ι) ℤ)[X][X]) (S := ℤ[X][X]) (mapRingHom (mapRingHom u)) _).trans ?_
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,pencil,Matrix.add_apply,diagonal_apply,
    Matrix.smul_apply,smul_eq_mul,map_add,map_mul,map_sub,map_one,Matrix.of_apply]
  split_ifs <;> simp [coe_mapRingHom,u]

open Topology in
theorem pencil_bound (low : ι → Prop) (A : ℝ) :
    ∃ D : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → ∀ M : Matrix ι ι ℤ,
      (∀ i j, |(M i j:ℝ)| ≤ exp (A*n)) →
      ∀ t z : ℕ → ℝ, ∀ w : ℝ, (∀ i, t i ≠ 0) → Tendsto t atTop (𝓝 0) →
      Tendsto z atTop (𝓝 w) → (∀ i, atPair (t i) (z i) (pencil low M).det = 0) →
      RootBound D (exp (B*n)) w := by
  let P := (pencil low (Matrix.of fun i j => MvPolynomial.X (R := ℤ) (i,j))).det
  obtain ⟨D,B,hB,h⟩ := fixed_bounds A P
  refine ⟨D,B,hB,fun n hn M hm t z w ht ht' hz he =>
    ⟨_,trailingCoeff_ne_zero.mpr (regular low M),?_,?_,first_coeff (Int.castRingHom ℝ) ht ht' hz (Eventually.of_forall he)⟩⟩
  all_goals
    let u := fun x : ι × ι => M x.1 x.2
    have hp : (pencil low M).det = P.map (mapRingHom (MvPolynomial.eval u)) :=
      (evaluate_pencil low M).symm
    rw [hp,trailingCoeff,coeff_map,coe_mapRingHom]
    first | exact (h n hn u (fun _ => hm _ _) _).1 | exact (h n hn u (fun _ => hm _ _) _).2

end Elimination

end Erdos125

namespace Erdos125.Elimination
open Finset Real Filter

/-! ## A square system of monomial multiples

On low degrees use the test equation. Above degree rd every monomial
is divisible by a d-th power, so use a stationary equation in one such
variable. Neither a Gröbner basis nor a nonsingularity hypothesis is needed.
-/

section
open MvPolynomial Topology
open scoped Classical

abbrev Form (r : ℕ) := MvPolynomial (Fin r) ℤ
abbrev Powers (r : ℕ) := Fin r →₀ ℕ
variable {r d N : ℕ}

def value (x : Fin r → ℝ) := eval₂Hom (Int.castRingHom ℝ) x (σ := Fin r)

def indices (r N : ℕ) : Finset (Powers r) := (Finsupp.finite_of_degree_le N).toFinset

@[simp] theorem in_indices {a : Powers r} :
    a ∈ indices r N ↔ Finsupp.degree a ≤ N := Set.Finite.mem_toFinset _

def Small (d : ℕ) (H : ℝ) (P : Form r) :=
  P.totalDegree ≤ d ∧ ∀ a, |(P.coeff a:ℝ)| ≤ H

def mono (a : Powers r) : Form r := monomial a 1

theorem large_power {a : Powers r} (h : ¬ Finsupp.degree a ≤ r*d) :
    ∃ i, Finsupp.single i d ≤ a := by
  by_contra! he
  apply h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.sum_le_sum (s := univ)
    (fun i _ => (lt_of_not_ge (mt Finsupp.single_le_iff.mpr (he i))).le)

theorem expand {P : Form r} (hp : P.totalDegree ≤ N) (x : Fin r → ℝ) :
    ∑ j : ↥(indices r N), (P.coeff j:ℝ) * value x (mono j) = value x P := by
  have h₁ (a : Powers r) : value x (mono a) = ∏ i, x i ^ a i := by
    rw [mono,value,eval₂Hom_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  have h₂ : P.support ⊆ indices r N :=
    fun _ h => in_indices.mpr ((le_totalDegree h).trans hp)
  simp_rw [h₁]
  change _ = eval₂ (Int.castRingHom ℝ) x P
  rw [eval₂_eq']
  refine (sum_attach (indices r N) (fun a => (P.coeff a:ℝ) * ∏ i, x i ^ a i)).trans ?_
  exact (sum_subset (f := fun a => (P.coeff a:ℝ) * ∏ i, x i ^ a i) h₂ (fun a _ h => by simp [MvPolynomial.notMem_support_iff.mp h])).symm

theorem shift_row {H : ℝ} (hh : 0 ≤ H) {m : Powers r} (hm : Finsupp.degree m ≤ r*d) {Q : Form r} (hq : Small d H Q) :
    Small (r*d+d) H (Q * mono m) := by
  refine ⟨(totalDegree_mul _ _).trans ?_,fun j => ?_⟩
  · have h : (mono m).totalDegree ≤ r*d := (totalDegree_monomial_le _ _).trans hm
    exact (Nat.add_le_add hq.1 h).trans_eq (Nat.add_comm ..)
  rw [mono,coeff_mul_monomial']
  split
  · simpa using hq.2 (j-m)
  simpa using hh

private theorem row {f : Fin r → Form r} {g : Form r} {H : ℝ} (hh : 0 ≤ H)
    (hf : ∀ i, Small d H (f i)) (hg : Small d H g)
    (a : ↥(indices r (r*d+d))) :
    ∃ P : Form r, Small (r*d+d) H P ∧
      ∀ t : ℝ, ∀ x : Fin r → ℝ, (∀ i, t*x i^d + (1-t)*value x (f i) = 0) →
        (if Finsupp.degree a.val ≤ r*d then (1-t)*value x g else t) * value x (mono a.val) +
          (1-t)*value x P = 0 := by
  by_cases h : Finsupp.degree a.val ≤ r*d
  · have hneg : Small d H (-g) := by
      refine ⟨by rw [totalDegree_neg]; exact hg.1,fun a => ?_⟩
      simp only [AddMonoidAlgebra.coeff_neg,neg_apply,Int.cast_neg,abs_neg]
      exact hg.2 a
    refine ⟨(-g) * mono a.val,?_,fun t x _ => ?_⟩
    · exact shift_row hh h hneg
    rw [ite_eq_left h,map_mul,map_neg]
    ring
  obtain ⟨i,hi⟩ := large_power h
  let m := a.val - Finsupp.single i d
  have he : Finsupp.single i d + m = a.val := add_tsub_cancel_of_le hi
  have hm : Finsupp.degree m ≤ r*d := by
    have ht := in_indices.mp a.property
    rw [← he,map_add,Finsupp.degree_single] at ht
    omega
  refine ⟨f i * mono m,shift_row hh hm (hf i),fun t x hx => ?_⟩
  have hu : mono a.val = X i ^ d * mono m := by
    rw [X_pow_eq_monomial,mono,mono,monomial_mul_monomial,he,one_mul]
  rw [ite_eq_right h,hu,map_mul,map_pow,map_mul,show value x (X i) = x i from eval₂_X _ _ _]
  linear_combination value x (mono m) * hx i

theorem continuous_value (P : Form r) : Continuous (fun x => value x P) := by
  change Continuous (fun x => eval₂ (Int.castRingHom ℝ) x P)
  simp only [eval₂_eq']
  fun_prop

theorem stationary_bound (r d : ℕ) (A : ℝ) :
    ∃ D : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n →
      ∀ (f : Fin r → Form r) (g : Form r),
        (∀ i, Small d (exp (A*n)) (f i)) → Small d (exp (A*n)) g →
      ∀ (t : ℕ → ℝ) (x : ℕ → Fin r → ℝ) (w : Fin r → ℝ),
        (∀ i, t i ≠ 0) → Tendsto t atTop (𝓝 0) → Tendsto x atTop (𝓝 w) →
        (∀ j i, t j * (x j i)^d + (1-t j)*value (x j) (f i) = 0) →
        RootBound D (exp (B*n)) (value w g) := by
  let I := indices r (r*d+d)
  let low := fun a : ↥I => Finsupp.degree a.val ≤ r*d
  obtain ⟨D,B,hB,hp⟩ := pencil_bound low A
  refine ⟨D,B,hB,fun n hn f g hf hg t x w ht ht' hx hs => ?_⟩
  choose P hP he using row (exp_pos _).le hf hg
  let M : Matrix ↥I ↥I ℤ := Matrix.of fun i j => (P i).coeff j.val
  let z := fun i => (1-t i)*value (x i) g
  have hz : Tendsto z atTop (𝓝 (value w g)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht').mul
      (((continuous_value g).tendsto w).comp hx)
  refine hp n hn M (fun i j => (hP i).2 j.val) t z _ ht ht' hz (fun k => ?_)
  let v := fun a : ↥I => value (x k) (mono a.val)
  have hv : v ≠ 0 := by
    intro hh
    have h := congrFun hh ⟨0,by simp [I]⟩
    simp [v,mono] at h
  apply singular low M _ _ hv
  intro i
  change _ + (1-t k) * (∑ j : ↥I, ((P i).coeff j.val:ℝ) * value (x k) (mono j.val)) = _
  rw [expand (hP i).1]
  by_cases h : Finsupp.degree i.val ≤ r*d <;> simpa [h,low,z,v] using he i _ _ (hs k)

end

/-! ## A common limiting minimum for every test polynomial -/
open MvPolynomial Topology Metric
open scoped Classical

variable {r d : ℕ}

@[simp] theorem value_X (x : Fin r → ℝ) (i) : value x (X i) = x i := eval₂_X _ _ _

theorem partial_deriv (P : Form r) (x : Fin r → ℝ) (i : Fin r) :
    HasDerivAt (fun u => value (Function.update x i u) P) (value x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C,map_zero,value,eval₂Hom_C]
    exact hasDerivAt_const _ _
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P j hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,value_X]
    have h : HasDerivAt (fun u => Function.update x i u j) (value x (pderiv i (X j))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      simp only [pderiv_X_of_ne he,map_zero,Function.update_of_ne he]
      exact hasDerivAt_const _ _
    simpa only [map_mul,value_X,Function.update_eq_self] using hp.fun_mul h

theorem gradient {P : Form r} {A n : ℝ} (hn : 1 ≤ n)
    (hp : Small d (exp (A*n)) P) (i : Fin r) :
    Small d (exp ((A+d+1)*n)) (pderiv i P) := by
  have h (a) (ha : a ∈ (pderiv i P).support) :
      Finsupp.degree a + 1 ≤ d := by
    have hm : a + Finsupp.single i 1 ∈ P.support := by
      rw [mem_support_iff] at ha ⊢
      rw [coeff_pderiv] at ha
      exact left_ne_zero_of_mul ha
    have hu : Finsupp.degree (a + Finsupp.single i 1) ≤ d := (le_totalDegree hm).trans hp.1
    rwa [map_add,Finsupp.degree_single] at hu
  refine ⟨Finset.sup_le (fun a ha => (Nat.le_succ _).trans (h a ha)),fun a => ?_⟩
  by_cases ha : a ∈ (pderiv i P).support
  · have hi : (a i:ℝ) + 1 ≤ d := by
      exact_mod_cast (Nat.add_le_add_right (Finsupp.le_degree i a) 1).trans (h a ha)
    have ht : (a i:ℝ) + 1 ≤ exp (((d:ℝ)+1)*n) := by
      linarith [le_mul_of_one_le_right (show 0 ≤ (d:ℝ)+1 by positivity) hn,
        add_one_le_exp (((d:ℝ)+1)*n)]
    rw [coeff_pderiv,Int.cast_mul,abs_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ a i+1),add_assoc A,add_mul,exp_add]
    exact mul_le_mul (hp.2 _) ht (by positivity) (by positivity)
  rw [MvPolynomial.notMem_support_iff.mp ha]
  simp [(exp_pos _).le]

private def penalty (d : ℕ) : Form r := ∑ i, (X i)^(d+1)

private def cost (d : ℕ) (P : Form r) (t : ℝ) (x : Fin r → ℝ) :=
  t / (d+1) * value x (penalty d) + (1-t) * value x P

private theorem stationary {t : ℝ} {P : Form r} {x : Fin r → ℝ}
    (h : IsLocalMin (cost d P t) x) (i : Fin r) :
    t*x i^d + (1-t)*value x (pderiv i P) = 0 := by
  have hm : IsLocalMin (cost d P t ∘ Function.update x i) (x i) :=
    IsLocalMin.comp_continuous (by simpa using h)
      ((continuous_update i).comp (continuous_const.prodMk continuous_id)).continuousAt
  have he := hm.hasDerivAt_eq_zero
    (((partial_deriv (penalty d) x i).const_mul (t/(d+1))).add
      ((partial_deriv P x i).const_mul (1-t)))
  have hd : value x (pderiv i (penalty d)) = ((d:ℝ)+1)*x i^d := by
    rw [penalty,map_sum,sum_eq_single i]
    · simp
    · intro j _ hj
      rw [pderiv_pow,pderiv_X_of_ne hj,mul_zero]
    simp
  rw [hd,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at he
  exact he

private theorem cost_limit {P : Form r} {t : ℕ → ℝ} {x : ℕ → Fin r → ℝ} {w : Fin r → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 w)) :
    Tendsto (fun j => cost d P (t j) (x j)) atTop (𝓝 (value w P)) := by
  have h (Q : Form r) := ((continuous_value Q).tendsto w).comp hx
  simpa [cost,Function.comp_def] using
    ((ht.div_const ((d:ℝ)+1)).mul (h (penalty d))).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul (h P))

/-- Compactness puts the minimizers in the interior eventually. There
is no parity requirement on the perturbation degree. -/
theorem minimum_bound (r d : ℕ) (A : ℝ) :
    ∃ D : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ n : ℝ, 1 ≤ n → ∀ P : Form r, Small d (exp (A*n)) P →
      ∀ y : Fin r → ℝ, ‖y‖ ≤ 4 → value y P < 1 →
      (∀ z, 4 ≤ ‖z‖ → 1 ≤ value z P) →
      ∃ w : Fin r → ℝ, value w P ≤ value y P ∧
        ∀ g, Small d (exp (A*n)) g → RootBound D (exp (B*n)) (value w g) := by
  obtain ⟨D,B,hB,h⟩ := stationary_bound r d (A+d+1)
  refine ⟨D,B,hB,fun n hn P hp y hy hy' hb => ?_⟩
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hy₀ : y ∈ closedBall (0 : Fin r → ℝ) 4 := by simpa [mem_closedBall] using hy
  have hc (s : ℝ) : Continuous (cost d P s) :=
    (continuous_const.mul (continuous_value (penalty d))).add
      (continuous_const.mul (continuous_value P))
  choose x hmem hm using fun j => (isCompact_closedBall (0 : Fin r → ℝ) 4).exists_isMinOn
    ⟨y,hy₀⟩ (hc (t j)).continuousOn
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hmem
  have htφ := ht'.comp hφ.tendsto_atTop
  have hle : value w P ≤ value y P :=
    le_of_tendsto_of_tendsto' (cost_limit htφ hw (d := d))
      (cost_limit htφ tendsto_const_nhds (d := d)) (fun j => hm (φ j) hy₀)
  have hi : w ∈ ball (0 : Fin r → ℝ) 4 := by
    rw [mem_ball,dist_zero_right]
    exact lt_of_not_ge fun h => hy'.not_ge ((hb w h).trans hle)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.eventually (isOpen_ball.eventually_mem hi))
  refine ⟨w,hle,fun g hg => ?_⟩
  have hg' : Small d (exp ((A+d+1)*n)) g := by
    refine ⟨hg.1,fun j => (hg.2 j).trans (exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
  exact h n hn _ _ (gradient hn hp) hg' _ _ _ (fun j => (ht (φ (j+N))).ne')
    (htφ.comp (tendsto_add_atTop_nat N)) (hw.comp (tendsto_add_atTop_nat N))
    (fun j => stationary ((hm (φ (j+N))).isLocalMin
      (closedBall_mem_nhds_of_mem (hN _ (Nat.le_add_left N j)))))

end Erdos125.Elimination
