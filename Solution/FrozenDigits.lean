module

public import Solution.Shifts
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Rational slopes from shared digit blocks -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real

/-! ## A quiet interval shared by many starts

Average the number of corrections in two adjacent windows on the
logarithmic scale. A single correction in the second window costs
as much as R+1 in the first.
-/

section
open scoped Classical

private theorem sliding {f : ℕ → ℕ} (hf : Monotone f) {K q r : ℕ} (ht : f (K+q) ≤ r) :
    ∑ k ∈ range K, (f (k+q) - f k) ≤ q*r := by
  have h : ∑ k ∈ range K, f (k+q) + ∑ k ∈ range q, f k =
      ∑ k ∈ range K, f k + ∑ k ∈ range q, f (K+k) := by
    simp_rw [add_comm _ q]
    rw [add_comm,← sum_range_add,← sum_range_add,add_comm q]
  have hb : ∑ k ∈ range q, f (K+k) ≤ q*r := by
    simpa using (Finset.sum_le_sum (s := range q) (g := fun _ => r)
      (fun k hk => (hf (Nat.add_le_add_left (mem_range.mp hk).le K)).trans ht))
  have he : ∑ k ∈ range K, f (k+q) =
      ∑ k ∈ range K, f k + ∑ k ∈ range K, (f (k+q)-f k) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => (Nat.add_sub_of_le (hf (Nat.le_add_right k q))).symm
  omega

theorem quiet_scale {S : Finset ℕ} {K r R q t : ℕ} (hK : 0 < K)
    (hq : 4*q*r ≤ K*(R+1)) (ht : 4*t*r ≤ K)
    (f : ℕ → ℕ → ℕ) (hf : ∀ i ∈ S, Monotone (f i))
    (hb : ∀ i ∈ S, f i (K+q+t) ≤ r) :
    ∃ k < K, ∃ T ⊆ S, S.card ≤ 2*T.card ∧
      ∀ i ∈ T, f i (k+q) ≤ f i k + R ∧ f i (k+q+t) = f i (k+q) := by
  let W := fun k i => f i (k+q) - f i k + (R+1)*(f i (k+q+t) - f i (k+q))
  have cost (i) (hi : i ∈ S) : 2 * (∑ k ∈ range K, W k i) ≤ K*(R+1) := by
    have hp := sliding (q := q) (hf i hi)
      (((hf i hi) (Nat.le_add_right (K+q) t)).trans (hb i hi))
    have hu := sliding (r := r) (K := K) (q := t) (f := fun k => f i (k+q))
      (fun _ _ h => hf i hi (Nat.add_le_add_right h _)) (by rw [add_right_comm]; exact hb i hi)
    simp only [W,sum_add_distrib,← mul_sum]
    simp_rw [add_right_comm _ t q] at hu
    nlinarith only [hp,hq,mul_le_mul_of_nonneg_left hu (Nat.zero_le (R+1)),
      mul_le_mul_of_nonneg_right ht (Nat.zero_le (R+1))]
  let C k := ∑ i ∈ S, W k i
  obtain ⟨k,hk,hm⟩ := exists_min_image (range K) C (nonempty_range_iff.mpr hK.ne')
  have hcost : 2*C k ≤ S.card*(R+1) := by
    apply le_of_mul_le_mul_left _ hK
    calc
      K*(2*C k) = ∑ _j ∈ range K, 2*C k := by simp
      _ ≤ ∑ j ∈ range K, 2*C j := sum_le_sum (fun j hj => Nat.mul_le_mul_left 2 (hm j hj))
      _ = ∑ i ∈ S, 2*(∑ j ∈ range K, W j i) := by
        simp only [C,← mul_sum]; rw [sum_comm]
      _ ≤ ∑ _i ∈ S, K*(R+1) := sum_le_sum cost
      _ = _ := by simp; ring
  let T := S.filter fun i => W k i ≤ R
  refine ⟨k,mem_range.mp hk,T,filter_subset _ _,?_,?_⟩
  · have hbad : (S.card-T.card)*(R+1) ≤ C k := by
      rw [← card_sdiff_of_subset (show T ⊆ S from filter_subset _ _)]
      calc
        _ = ∑ _i ∈ S \ T, (R+1) := by simp
        _ ≤ ∑ i ∈ S \ T, W k i := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hi,h⟩ := mem_sdiff.mp hi
          exact not_le.mp fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
        _ ≤ _ := sum_le_sum_of_subset sdiff_subset
    apply le_of_mul_le_mul_right _ (by omega : 0 < R+1)
    have hsub := Nat.mul_le_mul_right (R+1) (show S.card ≤ S.card-T.card+T.card by omega)
    rw [add_mul] at hsub
    rw [mul_assoc]
    omega
  intro i hi
  obtain ⟨hi,hw⟩ := mem_filter.mp hi
  have he := hf i hi (Nat.le_add_right (k+q) t)
  change f i (k+q) - f i k + (R+1)*(f i (k+q+t) - f i (k+q)) ≤ R at hw
  refine ⟨by omega,le_antisymm ?_ he⟩
  by_contra! hh
  have h := Nat.le_mul_of_pos_right (R+1) (Nat.sub_pos_of_lt hh)
  omega

end

/-! ## Recording only the occupied blocks

Use the difference of two rounded endpoints as a single signed digit.
Its size depends on the block length and is independent of its position.
-/

section
open scoped Classical

def rounded (b k : ℕ) (x : ℝ) := (round (x*b^k):ℝ) / (b:ℝ)^k

def blockDigit (b m : ℕ) (x : ℝ) (j : ℕ) : ℤ :=
  round (x*b^((j+1)*m)) - round (x*b^(j*m)) * (b:ℤ)^m

def occupied (i m Q : ℕ) (x : ℝ) :=
  (range Q).filter fun j => j = 0 ∨
    pairedChanges i (j*m) x < pairedChanges i ((j+1)*m) x

theorem paired_mono (i : ℕ) (x : ℝ) : Monotone (fun k => pairedChanges i k x) :=
  fun _ _ h => Nat.add_le_add (changes_mono _ _ h) (changes_mono _ _ h)

theorem occupied_size {i m Q R : ℕ} {x : ℝ} (hq : 0 < Q)
    (h : pairedChanges i (Q*m) x ≤ pairedChanges i m x + R) :
    (occupied i m Q x).card ≤ R+1 := by
  let f := fun k => pairedChanges i (k*m) x
  have hf : Monotone f := fun _ _ h => paired_mono _ _ (Nat.mul_le_mul_right m h)
  have he : (occupied i m Q x).erase 0 ⊆ Ico 1 Q := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne,mem_range.mp (mem_filter.mp hj).1⟩
  have ht : ((occupied i m Q x).erase 0).card ≤ R := by
    calc
      _ = ∑ _j ∈ (occupied i m Q x).erase 0, 1 := by simp
      _ ≤ ∑ j ∈ (occupied i m Q x).erase 0, (f (j+1) - f j) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        exact Nat.sub_pos_of_lt ((mem_filter.mp hj').2.resolve_left hne)
      _ ≤ ∑ j ∈ Ico 1 Q, (f (j+1) - f j) := sum_le_sum_of_subset he
      _ ≤ R := by
        have hz : (∑ j ∈ Ico 1 Q, (f (j+1)-f j)) + f 1 = f Q := by
          clear h he
          induction Q, hq using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [sum_Ico_succ_top hk,add_right_comm,ih,Nat.add_sub_of_le (hf (Nat.le_succ k))]
        rw [show f 1 = pairedChanges i m x by simp [f]] at hz
        change f Q ≤ _ at h
        omega
  have := card_le_card (show occupied i m Q x ⊆ insert 0 ((occupied i m Q x).erase 0) from
    fun j hj => by by_cases hz : j = 0 <;> simp [hz,hj])
  exact this.trans ((card_insert_le _ _).trans (by omega))

theorem block_digit_bound {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : ℝ) (j : ℕ) :
    |(blockDigit b m x j:ℝ)| ≤ (b:ℝ)^m := by
  have hp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h₁ := abs_sub_round (x*(b:ℝ)^((j+1)*m))
  have h₂ := mul_le_mul_of_nonneg_right (abs_sub_round (x*b^(j*m))) (by positivity : 0 ≤ (b:ℝ)^m)
  rw [← abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^m),← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^m)] at h₂
  unfold blockDigit
  push_cast
  rw [Nat.succ_mul,pow_add] at h₁ ⊢
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [one_le_pow₀ hp (n := m)]

theorem rounded_sum {b : ℕ} (hb : 0 < b) (m Q : ℕ) (x : ℝ) (U : Finset ℕ)
    (hu : U ⊆ range Q)
    (hz : ∀ j < Q, j ∉ U → changes b ((j+1)*m) x = changes b (j*m) x) :
    rounded b (Q*m) x =
      round x + ∑ j ∈ U, (blockDigit b m x j:ℝ) * ((b:ℝ)^((j+1)*m))⁻¹ := by
  rw [sum_subset hu]
  · have eq (j : ℕ) : (blockDigit b m x j:ℝ) * ((b:ℝ)^((j+1)*m))⁻¹ =
        rounded b ((j+1)*m) x - rounded b (j*m) x := by
      unfold rounded blockDigit
      push_cast
      rw [Nat.succ_mul,pow_add]
      field_simp
    simp_rw [eq]
    rw [sum_range_sub (fun j => rounded b (j*m) x)]
    simp [rounded]
  intro j hj hn
  have h := round_quiet (show j*m ≤ (j+1)*m by rw [Nat.succ_mul]; omega)
    (hz j (mem_range.mp hj) hn)
  rw [show (j+1)*m-j*m = m by rw [Nat.succ_mul]; omega] at h
  unfold blockDigit
  push_cast
  rw [h,sub_self,zero_mul]

end

/-! ## Exact rational products across a gap in both digit records -/

section
open scoped Classical

variable {n N h : ℕ} {S : Finset ℕ}

private theorem endpoint {b : ℕ} (hb : 3 ≤ b) (hb' : b ≤ 4)
    (hn : 3 ≤ n) (hN : n ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (1/12:ℝ) 1)
    (hc : changes b N x = changes b n x) :
    let a := round (x*b^n)
    1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ exp (4*n) ∧
    |log (a:ℝ) - (log x + n*log b)| ≤ 4*exp (-((N:ℝ)-n)/2) := by
  intro a
  have hp : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hq : (b:ℝ) ≤ 4 := by exact_mod_cast hb'
  have hu : (0:ℝ) < b := by linarith
  have hx' : 0 < x := by linarith [hx.1]
  have hpow : (27:ℝ) ≤ b^n := by
    exact_mod_cast (show 27 ≤ b^n from (Nat.pow_le_pow_left hb 3).trans
      (Nat.pow_le_pow_right (by omega) hn))
  have ht := mul_le_mul_of_nonneg_right hx.1 (by positivity : (0:ℝ) ≤ b^n)
  have ha : 1 ≤ (a:ℝ) := by unfold a; linarith [(abs_le.mp (abs_sub_round (x*b^n))).2]
  refine ⟨ha,?_,?_⟩
  · have he : 2*(b:ℝ)^n ≤ exp (4*n) := by
      rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),log_pow]
      nlinarith [log_le_sub_one_of_pos hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
        show (3:ℝ) ≤ n by exact_mod_cast hn]
    unfold a
    linarith [(abs_le.mp (abs_sub_round (x*b^n))).1,
      mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ b^n) hx.2]
  rw [← log_pow,← log_mul hx'.ne' (by positivity)]
  refine (log_diff (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hr := abs_sub_round (x*b^N)
  rw [round_quiet hN hc,show x*(b:ℝ)^N = x*b^n*b^(N-n) by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hN],← sub_mul,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < b^(N-n))] at hr
  rw [abs_sub_comm]
  refine ((le_div_iff₀ (by positivity : (0:ℝ) < b^(N-n))).mpr
    (hr.trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans ?_
  rw [one_div,← exp_log (by positivity : 0 < (b:ℝ)^(N-n)),← exp_neg,exp_le_exp,log_pow,
    Nat.cast_sub hN]
  have hl : 1/2 ≤ log b := by
    have hi : (b:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; linarith
    linarith [one_sub_inv_le_log_of_pos hu]
  nlinarith [show (n:ℝ) ≤ N by exact_mod_cast hN]

private theorem log_integer {p q : ℤ} (hp : 0 < (p:ℝ)) (hq : 0 < (q:ℝ))
    {M : ℝ} (hp' : (p:ℝ) ≤ exp M) (hq' : (q:ℝ) ≤ exp M)
    (he : |log (p:ℝ)-log (q:ℝ)| < exp (-M)) : p = q := by
  wlog h : p ≤ q generalizing p q
  · exact (this hq hp hq' hp' (by rwa [abs_sub_comm]) (by omega)).symm
  by_contra hne
  have h₁ : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
  have hl := one_sub_inv_le_log_of_pos (div_pos hq hp)
  rw [inv_div,log_div hq.ne' hp.ne'] at hl
  have hh : exp (-M) ≤ 1 - (p:ℝ)/q := by
    rw [exp_neg,show 1 - (p:ℝ)/q = (q-p:ℝ)/q by rw [sub_div,div_self hq.ne']]
    exact (one_div_le_one_div_of_le hq hq' |>.trans' (le_of_eq (one_div _).symm)).trans
      (div_le_div_of_nonneg_right (by linarith) hq.le)
  exact he.not_ge (hh.trans (hl.trans (by rw [abs_sub_comm]; exact le_abs_self _)))

def freeze (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℚ :=
  (round (ratio i*x i*4^n):ℚ) / round (x i*3^n) * (3^n / 4^n)

def Frozen (S : Finset ℕ) (h n : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i ∈ S, 0 < rounded 3 n (x i) ∧ 0 < rounded 4 n (ratio i*x i) ∧
    (freeze n x i:ℝ) = rounded 4 n (ratio i*x i) / rounded 3 n (x i)) ∧
  Tracks S (fun i => log (freeze n x i:ℝ)) 0 (exp (-(30*h*n))) ∧
  ∀ f g : Fin h → ℕ, (∀ j, f j ∈ S) → (∀ j, g j ∈ S) →
    (∏ j, ratio (f j)) = ∏ j, ratio (g j) →
    (∏ j, freeze n x (f j)) = ∏ j, freeze n x (g j)

private theorem transfer (hh : 1 ≤ h) (hn : 3 ≤ n)
    (a b : ℕ → ℤ) (c : ℝ)
    (hb : ∀ i ∈ S, 0 < (a i:ℝ) ∧ (a i:ℝ) ≤ exp (4*n) ∧
      0 < (b i:ℝ) ∧ (b i:ℝ) ≤ exp (4*n))
    (ht : Tracks S (fun i => log (b i:ℝ) - log (a i:ℝ)) c (exp (-(30*h*n))))
    {f g : Fin h → ℕ} (hf : ∀ j, f j ∈ S) (hg : ∀ j, g j ∈ S)
    (he : (∏ j, ratio (f j)) = ∏ j, ratio (g j)) :
    (∏ j, b (f j)) * (∏ j, a (g j)) = (∏ j, b (g j)) * (∏ j, a (f j)) := by
  let P (u v : Fin h → ℕ) := (∏ j, b (u j)) * (∏ j, a (v j))
  have bounds (u v : Fin h → ℕ) (hu : ∀ j, u j ∈ S) (hv : ∀ j, v j ∈ S) :
      0 < (P u v:ℝ) ∧ (P u v:ℝ) ≤ exp (8*h*n) ∧
      log (P u v:ℝ) = (∑ j, log (b (u j):ℝ)) + ∑ j, log (a (v j):ℝ) := by
    have h₁ (j) := (hb _ (hu j)).2.2.1
    have h₂ (j) := (hb _ (hv j)).1
    have h₃ := prod_pos (s := univ) (fun j _ => h₁ j)
    have h₄ := prod_pos (s := univ) (fun j _ => h₂ j)
    simp only [P,Int.cast_mul,Int.cast_prod]
    refine ⟨mul_pos h₃ h₄,?_,?_⟩
    · rw [show (8:ℝ)*h*n = h*(4*n) + h*(4*n) by ring,exp_add,exp_natCast_mul]
      have hc : exp (4*n) ^ h = ∏ _j : Fin h, exp (4*n) := by simp
      rw [hc]
      exact mul_le_mul (prod_le_prod₀ (fun j _ => (h₁ j).le) (fun j _ => (hb _ (hu j)).2.2.2))
        (prod_le_prod₀ (fun j _ => (h₂ j).le) (fun j _ => (hb _ (hv j)).2.1)) h₄.le
        (prod_pos (fun _ _ => exp_pos _)).le
    rw [log_mul h₃.ne' h₄.ne',log_prod (fun j _ => (h₁ j).ne'),log_prod (fun j _ => (h₂ j).ne')]
  obtain ⟨h₁,h₂,h₃⟩ := bounds f g hf hg
  obtain ⟨h₄,h₅,h₆⟩ := bounds g f hg hf
  apply log_integer h₁ h₄ h₂ h₅
  rw [h₃,h₆]
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hk := ht.sum f g hf hg he
  simp only [sum_sub_distrib] at hk
  refine lt_of_le_of_lt ?_ (show (2:ℝ)*h*exp (-(30*h*n)) < exp (-(8*h*n)) from ?_)
  · convert hk using 2
    ring
  calc
    _ < exp (2*h) * exp (-(30*h*n)) :=
      mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (2*h)]) (exp_pos _)
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; nlinarith

theorem frozen_digits (hh : 1 ≤ h) (hn : 3 ≤ n) (hN : 100*h*n ≤ N)
    (x : ℕ → ℝ) (hx : ∀ i ∈ S, x i ∈ Set.Icc (1/3:ℝ) 1)
    (hc : ∀ i ∈ S, pairedChanges i N (x i) = pairedChanges i n (x i)) : Frozen S h n x := by
  let a := fun i => round (x i*3^n)
  let b := fun i => round (ratio i*x i*4^n)
  let c := n*log 4-n*log 3
  let e := exp (-((N:ℝ)-n)/2)
  have hle : n ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < 100*h by omega)).trans hN
  have he : 8*e ≤ exp (-(30*h*n)) := by
    have hu : (100:ℝ)*h*n ≤ N := by exact_mod_cast hN
    have hv : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hw : (3:ℝ) ≤ n := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 8] : (8:ℝ) ≤ exp 8) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith
  have info (i) (hi : i ∈ S) :
      0 < (a i:ℝ) ∧ (a i:ℝ) ≤ exp (4*n) ∧ 0 < (b i:ℝ) ∧ (b i:ℝ) ≤ exp (4*n) ∧
        |log (b i:ℝ) - log (a i:ℝ) - (log (ratio i) + c)| ≤ exp (-(30*h*n)) := by
    have h₁ := changes_mono 3 (x i) hle
    have h₂ := changes_mono 4 (ratio i*x i) hle
    have h₃ := hc i hi
    simp only [pairedChanges] at h₃
    dsimp at h₁ h₂
    have hp := hx i hi
    have hr := ratio_bounds i
    have hp' : ratio i*x i ∈ Set.Icc (1/12:ℝ) 1 :=
      ⟨by nlinarith [hp.1,hr.1],by nlinarith [hp.1,hp.2,hr.1,hr.2]⟩
    obtain ⟨h₄,h₅,h₆⟩ := endpoint le_rfl (by decide : 3 ≤ 4) hn hle
      (show x i ∈ Set.Icc (1/12:ℝ) 1 from ⟨by linarith [hp.1],hp.2⟩) (by omega)
    obtain ⟨h₇,h₈,h₉⟩ := endpoint (by decide : 3 ≤ 4) le_rfl hn hle hp' (by omega)
    refine ⟨zero_lt_one.trans_le h₄,h₅,zero_lt_one.trans_le h₇,h₈,le_trans ?_ he⟩
    rw [log_mul (by linarith [hr.1] : ratio i ≠ 0) (by linarith [hp.1] : x i ≠ 0)] at h₉
    unfold a b c e
    rw [abs_le] at h₆ h₉ ⊢
    constructor <;> linarith
  have ht : Tracks S (fun i => log (b i:ℝ) - log (a i:ℝ)) c (exp (-(30*h*n))) :=
    fun i hi => (info i hi).2.2.2.2
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨ha,_,hb,_⟩ := info i hi
    refine ⟨div_pos ha (by positivity),div_pos hb (by positivity),?_⟩
    unfold freeze rounded
    push_cast
    simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring
  · intro i hi
    obtain ⟨ha,_,hb,_⟩ := info i hi
    change |log ((((b i:ℚ)/(a i:ℚ)*(3^n/4^n):ℚ):ℝ)) - _| ≤ _
    push_cast
    rw [log_mul (div_pos hb ha).ne' (by positivity),log_div hb.ne' ha.ne',
      log_div (by positivity) (by positivity),log_pow,log_pow]
    convert ht i hi using 2
    unfold c
    ring
  intro f g hf hg hfg
  have hab (i) (hi : i ∈ S) := info i hi
  have heq := transfer hh hn a b c (fun i hi => by
    obtain ⟨ha,ha',hb,hb',_⟩ := hab i hi
    exact ⟨ha,ha',hb,hb'⟩) ht hf hg hfg
  have hne (i) (hi : i ∈ S) : (a i:ℚ) ≠ 0 := by
    have ha : 0 < (a i:ℝ) := (info i hi).1
    exact_mod_cast (show a i ≠ 0 by exact_mod_cast ha.ne')
  simp only [freeze,prod_mul_distrib,prod_div_distrib]
  congr 1
  rw [div_eq_div_iff (prod_ne_zero_iff.mpr fun j _ => hne _ (hf j))
    (prod_ne_zero_iff.mpr fun j _ => hne _ (hg j))]
  change (∏ j, (b (f j):ℚ)) * (∏ j, (a (g j):ℚ)) = (∏ j, (b (g j):ℚ)) * (∏ j, (a (f j):ℚ))
  exact_mod_cast heq

end

/-! ## Excluding small polynomials at quotients of the rational slopes -/
open Polynomial IsFractionRing

private theorem root_fraction {p : ℤ[X]} {q : ℚ} {H : ℝ} (hq : 0 < q)
    (hp : p ≠ 0) (hc : ∀ i, |(p.coeff i:ℝ)| ≤ exp H) (he : aeval q p = 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ log a ≤ H ∧ log b ≤ H ∧ (q:ℝ) = (a:ℝ)/b := by
  let k := p.natTrailingDegree
  have hd : X^k ∣ p := X_pow_dvd_iff.mpr fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨r,hr⟩ := hd
  have e (j) : r.coeff j = p.coeff (j+k) := by rw [hr,coeff_X_pow_mul]
  have hn : r.coeff 0 ≠ 0 := by
    rw [e,zero_add]
    exact trailingCoeff_ne_zero.mpr hp
  rw [hr,map_mul,map_pow,aeval_X] at he
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero k hq.ne')
  let a := num ℤ q
  let b : ℤ := den ℤ q
  have hdiv : (a:ℚ)/b = q := by
    have h := mk'_num_den ℤ q
    rw [mk'_eq_div] at h
    exact h
  have hp' : 0 < (a:ℚ)/b := hdiv.symm ▸ hq
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr fun h => by simp [h] at hp'
  have hb : 0 < b.natAbs := Int.natAbs_pos.mpr fun h => by simp [h] at hp'
  have bound {s : ℤ} (hs : 0 < s.natAbs) (j) (hj : r.coeff j ≠ 0)
      (h : s ∣ r.coeff j) : log s.natAbs ≤ H := by
    rw [log_le_iff_le_exp (by positivity)]
    refine (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hj)
      (Int.natAbs_dvd_natAbs.mpr h))).trans ?_
    rw [e,Nat.cast_natAbs,Int.cast_abs]
    exact hc _
  have hr' : r ≠ 0 := fun h => hn (by simp [h])
  refine ⟨_,_,ha,hb,bound ha 0 hn (num_dvd_of_is_root hz),
    bound hb _ (leadingCoeff_ne_zero.mpr hr') (den_dvd_of_is_root hz),?_⟩
  rw [Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs,← abs_div]
  have eq := congrArg (Rat.cast : ℚ → ℝ) hdiv
  push_cast at eq
  rw [eq,abs_of_pos (Rat.cast_pos.mpr hq)]

def HighQuotients (S : Finset ℕ) (u : ℕ → ℚ) (H : ℝ) :=
  (∀ i ∈ S, 0 < u i) ∧ ∀ i ∈ S, ∀ j ∈ S, i < j →
    ∀ p : ℤ[X], p ≠ 0 → (∀ k, |(p.coeff k:ℝ)| ≤ exp H) → aeval (u i/u j) p ≠ 0

theorem Frozen.high {s d h n : ℕ} {x : ℕ → ℝ} {H : ℝ} {S : Finset ℕ}
    (hf : Frozen S h n x) (hs : S ⊆ Icc s (s+d)) (hsep : SpacedStarts n S)
    (hh : 1 ≤ h) (hH : 1 ≤ H) (hu : H ≤ n)
    (ht : logFactor * (1+log d)*H ≤ n) :
    HighQuotients S (freeze n x) H := by
  have hp (i) (hi : i ∈ S) : 0 < (freeze n x i:ℝ) := by
    obtain ⟨a,b,c⟩ := hf.1 i hi
    rw [c]
    exact div_pos b a
  have hq (i) (hi : i ∈ S) : 0 < freeze n x i := Rat.cast_pos.mp (hp i hi)
  refine ⟨hq,fun i hi j hj hij p hne hc he => ?_⟩
  obtain ⟨a,b,ha,hb,ha',hb',heq⟩ := root_fraction (div_pos (hq i hi) (hq j hj)) hne hc he
  have hd : j-i ≤ d := by
    have := mem_Icc.mp (hs hj)
    have := mem_Icc.mp (hs hi)
    omega
  have h₁ : a < 3^(j-i) := by
    have hj' := hsep i hi j hj hij
    have h₃ : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    rw [← log_lt_log_iff (by positivity) (by positivity),log_pow]
    exact (ha'.trans hu).trans_lt ((Nat.cast_lt.mpr (by omega : n < j-i)).trans_le
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h₃))
  have hl := ratio_log_gap hij hd ha hb h₁ hH ha' hb'
  rw [Rat.cast_div] at heq
  have he' := congrArg log heq
  rw [log_div (hp _ hi).ne' (hp _ hj).ne',log_div (by positivity) (by positivity)] at he'
  have h₂ := abs_le.mp (hf.2.1 i hi)
  have h₃ := abs_le.mp (hf.2.1 j hj)
  have h₄ : 4 * exp (-(30*h*n)) ≤ exp (-(logFactor * (1+log d)*H)) := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 4] : (4:ℝ) ≤ exp 4) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    nlinarith [hH.trans hu,show (1:ℝ) ≤ h by exact_mod_cast hh]
  apply hl.not_ge
  refine le_trans ?_ h₄
  rw [show (4:ℝ)*_ = 2*(2*exp (-(30*h*n))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end Erdos125
