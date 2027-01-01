module

public import Solution.Selection

/-! # A size bound for the selected family -/

@[expose] public section
noncomputable section
namespace Erdos125.Scan
open Finset Real Filter

/-! ## Conditional coding on a short interval -/

section
open scoped Classical

variable {a b s n : ℕ} {x y : ℝ}

theorem expense_add (s a n : ℕ) (x : ℝ) :
    expense s (a+n) x = expense s a x + expense (s+a) n (tern a x) := by
  have h (b a n : ℕ) (y : ℝ) : cost b (a+n) y = cost b a y + cost b n (y*b^a) := by
    have ht := mask_add b a n y
    rwa [mask,mask,mask,← exp_add,exp_eq_exp,← neg_add,neg_inj] at ht
  simp only [expense,span_add,h 3 a,h 4 (span s a),fourth_phase,Nat.cast_ofNat]
  unfold tern
  ring

theorem expense_mono (hab : a ≤ b) (s : ℕ) (x : ℝ) :
    expense s a x ≤ expense s b x := by
  have h {i j : ℕ} (hij : i ≤ j) (c : ℕ) (y : ℝ) : cost c i y ≤ cost c j y := by
    have he := mask_anti hij c y
    rwa [mask,mask,exp_le_exp,neg_le_neg_iff] at he
  exact add_le_add (h hab ..) (h (span_mono s hab) ..)

theorem tag_diam (h : tag a x = tag a y) (n : ℕ) :
    tag (a+n) x - tag (a+n) y < (3:ℤ)^n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [← Nat.add_assoc,tag_step,tag_step,pow_succ]
    have := digit_bound (tern (a+n) x)
    have := digit_bound (tern (a+n) y)
    omega

private theorem compare_tag (s n : ℕ) (x : ℝ) :
    exp (-expense s n x) ≤ exp (98*π) * paired mask s n (tag n x) := by
  let y := (tag n x:ℝ)/3^n
  have he : |y-x| * 3^n ≤ 1 := by
    rw [← abs_of_pos (by positivity : 0 < (3:ℝ)^n),← abs_mul,sub_mul,
      show y * 3^n = tag n x from div_mul_cancel₀ _ (by positivity),abs_sub_comm]
    exact (abs_sub_round (tern n x)).trans (by norm_num)
  have hh := expense_variation s n y x
  have hu : paired mask s n (tag n x) = exp (-expense s n y) := by
    simp [paired,mask,expense,y,exp_add,mul_div_assoc,mul_comm]
  rw [hu,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 98*π by positivity)]

def slack (n : ℕ) := 98*π+4+powerCost n

theorem short_code (h : tilted s n ≤ exp (powerCost n))
    {T : Finset ℝ} (ht : Fixed T (tag a)) :
    Kraft T (tag (a+n)) (fun x => slack n + expense s n (tern a x)) := by
  apply kraft_bound
  intro S hs hi
  by_cases he : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp he,(exp_pos _).le]
  obtain ⟨u,hu,hm⟩ := S.exists_min_image (tag (a+n)) he
  let z := tag (a+n) u
  let i := fun x => (tag (a+n) x-z).toNat
  have hi' (x) (hx : x ∈ S) : z + (i x:ℤ) = tag (a+n) x := by
    have h : z ≤ tag (a+n) x := hm x hx
    unfold i; omega
  have hs' : S.image i ⊆ range (3^n) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have h : (i x:ℤ) < 3^n := by
      have := tag_diam (ht x (hs hx) u (hs hu)) n
      have := hi' x hx
      unfold z at *
      omega
    exact mem_range.mpr (by exact_mod_cast h)
  have hinj : Set.InjOn i ↑S := by
    intro x hx y hy h
    apply hi hx hy
    rw [← hi' x hx,← hi' y hy,h]
  calc
    _ ≤ exp (98*π) * ∑ j ∈ S.image i, paired mask s n (z+j) := by
      rw [sum_image hinj,mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [← Int.cast_natCast,← Int.cast_add,hi' x hx,
        show tag (a+n) x = tag n (tern a x) by simp [tag,tern,pow_add,mul_assoc]]
      exact compare_tag ..
    _ ≤ exp (98*π) * (4 * exp (powerCost n)) := by
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      exact (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ =>
        (paired_mask_pos ..).le)).trans ((translate_mask ..).trans
          (mul_le_mul_of_nonneg_left h (by norm_num)))
    _ ≤ _ := by
      rw [slack,exp_add,exp_add,mul_assoc]
      gcongr
      linarith [add_one_le_exp 4]


namespace Law
variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (s : ℕ) (x : Ω → ℝ)

def spent (a : ℕ) := ∑ u, μ.p u * expense s a (x u)

theorem spent_mono : Monotone (μ.spent s x) :=
  fun _ _ h => sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
    (expense_mono h s (x u)) (μ.pos u).le)

theorem spent_zero : μ.spent s x 0 = 0 := by simp [spent,expense,span,cost]

theorem local_cost (a : ℕ) (h : ∀ s, tilted s n ≤ exp (powerCost n)) :
    ∑ t ∈ Ico a (a+n), μ.inc x t ≤
      μ.spent s x (a+n) - μ.spent s x a + slack n := by
  have hh := μ.conditional (X := tag a ∘ x) (Y := tag (a+n) ∘ x)
    (c := fun u => slack n + expense (s+a) n (tern a (x u)))
    (fun T ht => (short_code (h (s+a)) ht.image).of_map x (fun _ hu => mem_image_of_mem x hu))
  rw [μ.inc_sum x (Nat.le_add_right ..)]
  simp only [spent,expense_add s a n,mul_add,sum_add_distrib,μ.mean_const] at hh ⊢
  linarith only [hh]

end Law

end

/-! ## Next-digit prediction away from low-defect starts -/

section
open scoped Classical

variable {s j m t : ℕ} {T θ P x y : ℝ}

def Regular (s j m : ℕ) (T : ℝ) :=
  ∀ a ∈ Icc j (j+m), 16*T < defect (s+a) m

private theorem fork (h : tag t x ≠ tag t y) (hc : |x-y| * 3^(t+1) ≤ 1) (s : ℕ) :
    1/2 ≤ toll s x t + toll s y t := by
  have hd : |tern t x - tern t y| ≤ 1/3 := by
    rw [tern,tern,← sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^t)]
    rw [pow_succ] at hc
    linarith
  have hx := abs_le.mp (le_refl (residue (tern t x)))
  have hy := abs_le.mp (le_refl (residue (tern t y)))
  have he : (tag t x:ℝ) + 1 ≤ tag t y ∨ (tag t y:ℝ) + 1 ≤ tag t x := by
    exact_mod_cast (show tag t x + 1 ≤ tag t y ∨ tag t y + 1 ≤ tag t x by omega)
  unfold tag at he
  unfold toll
  obtain ⟨_,_⟩ := abs_le.mp hd
  rcases he with he|he <;> linarith [res_nn (quat s t x),res_nn (quat s t y)]

theorem predict (hm : 0 < m) (ht : 4*T < m) (hr : Regular s j m T)
    (hx : load s (Ico j (j+2*m)) x ≤ T) (hy : load s (Ico j (j+2*m)) y ≤ T)
    (h : tag j x = tag j y) : tag (j+1) x = tag (j+1) y := by
  have hc (a : ℕ) (ha : j ≤ a) (hb : a ≤ j+m+1) : |x-y| * 3^a ≤ 1 := by
    induction a,ha using Nat.le_induction with
    | base => exact tag_close h
    | succ a ha ih =>
      have hp (z) (hz : load s (Ico j (j+2*m)) z ≤ T) :
          ∀ t ∈ Ico a (a+1), Pass s (a+m) z t := by
        intro t ht
        obtain rfl : a = t := by obtain ⟨_,_⟩ := mem_Ico.mp ht; omega
        rw [Pass,Nat.add_sub_cancel_left]
        have hs : Ico a (a+m) ⊆ Ico j (j+2*m) := Ico_subset_Ico ha (by omega)
        exact (mul_le_mul_of_nonneg_left ((load_mono hs s z).trans hz) (by norm_num)).trans_lt
          (hr a (mem_Icc.mpr ⟨ha,by omega⟩))
      exact pass_close (Nat.le_succ a) (by omega) (hp x hx) (hp y hy) (ih (by omega))
  by_contra hn
  have hs : Ico (j+1) (j+m+1) ⊆ Ico j (j+2*m) := Ico_subset_Ico (by omega) (by omega)
  have hh := sum_le_sum (s := Ico (j+1) (j+m+1)) fun a ha =>
    fork (fun h => hn (tag_prefix (mem_Ico.mp ha).1 h))
      (hc (a+1) (by have := (mem_Ico.mp ha).1; omega) (mem_Ico.mp ha).2) s
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show j+m+1-(j+1) = m by omega,sum_add_distrib] at hh
  have h₁ := (load_mono hs s x).trans hx
  have h₂ := (load_mono hs s y).trans hy
  unfold load at h₁ h₂
  linarith

theorem light_code (hm : 0 < m) (ht : 4*T < m) (hr : Regular s j m T)
    (hθ : 0 < θ) (hp : 0 < P) (hb : 5/θ ≤ θ/P*T)
    {S : Finset ℝ} (hs : Fixed S (tag j)) :
    Kraft S (tag (j+1)) (fun x => θ + θ/P * load s (Ico j (j+2*m)) x) := by
  apply kraft_bound
  intro U hu hi
  let f := load s (Ico j (j+2*m))
  have hsize : U.card ≤ 3+2 := by
    refine tag_card (fun x hx y hy => ?_) hi
    rw [pow_succ,← mul_assoc]
    push_cast
    linarith [tag_close (hs x (hu hx) y (hu hy))]
  let p := fun x => f x ≤ T
  have hl : (U.filter p).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact hi hx hy (predict hm ht hr hx' hy' (hs x (hu hx) y (hu hy)))
  rw [← sum_filter_add_sum_filter_not U p]
  refine le_trans (add_le_add (b := (1:ℝ)) (d := θ) ?_ ?_) (by linarith [add_one_le_exp θ])
  · refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun u _ =>
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (load_nn ..))))) ?_
    simpa using hl
  · have hh : (U.filter (fun x => ¬p x)).card ≤ 5 := (card_filter_le ..).trans hsize
    refine le_trans (sum_le_sum (g := fun _ => θ/5) ?_) ?_
    · intro u hu
      have he := hb.trans (mul_le_mul_of_nonneg_left (not_le.mp (mem_filter.mp hu).2).le
        (div_pos hθ hp).le)
      rw [exp_neg,inv_le_comm₀ (exp_pos _) (by positivity),inv_div]
      exact he.trans (by linarith [add_one_le_exp (θ/P*f u)])
    · rw [sum_const,nsmul_eq_mul]
      have hc : ((U.filter (fun x => ¬p x)).card:ℝ) ≤ 5 := by exact_mod_cast hh
      nlinarith

theorem Law.light {Ω : Type} [Fintype Ω] (μ : Law Ω) (x : Ω → ℝ)
    (hm : 0 < m) (ht : 4*T < m) (hr : Regular s j m T)
    (hθ : 0 < θ) (hp : 0 < P) (hb : 5/θ ≤ θ/P*T)
    (he : ∑ t ∈ Ico j (j+2*m), μ.avg s x t ≤ P) :
    μ.inc x j ≤ 2*θ := by
  have hh := μ.conditional (X := tag j ∘ x) (Y := tag (j+1) ∘ x)
    (c := fun u => θ + θ/P * load s (Ico j (j+2*m)) (x u))
    (fun A ha => (light_code hm ht hr hθ hp hb ha.image).of_map x
      (fun _ hu => mem_image_of_mem x hu))
  simp only [mul_add,sum_add_distrib,μ.mean_const,mul_left_comm (μ.p _) (θ/P),← mul_sum] at hh
  rw [μ.avg_sum] at he
  have hl := mul_le_mul_of_nonneg_left he (div_pos hθ hp).le
  rw [div_mul_cancel₀ _ hp.ne'] at hl
  unfold inc
  linarith only [hl,hh]

end

/-! ## Counting positions near an exceptional start -/

section
open scoped Classical

variable {s n m : ℕ} {T : ℝ}

def rare (s n m : ℕ) (T : ℝ) :=
  (range n).filter fun a => (defect (s+a) m:ℝ) ≤ 16*T

def vicinity (s n m : ℕ) (T : ℝ) :=
  (rare s n m T).biUnion fun a => Icc (a-m) a

theorem regular_of_far {j : ℕ} (hm : 0 < m) (hj : j+2*m ≤ n)
    (h : j ∉ vicinity s n m T) : Regular s j m T := by
  intro a ha
  obtain ⟨_,_⟩ := mem_Icc.mp ha
  exact lt_of_not_ge fun he => h (mem_biUnion.mpr ⟨a,
    mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,mem_Icc.mpr (by omega)⟩)

def LongEnough (s m : ℕ) := 200 + 2*logFactor*(1+log (2*s)) ≤ m

theorem rare_size (hn : n ≤ s) (hm : 0 < m) (hl : LongEnough s m) (T : ℝ) :
    ((rare s n m T).card:ℝ) ≤ 4 * exp (8 + 16*T*log m) := by
  let D := rare s n m T
  have hu (i j : ℕ) (hj : j ∈ D) (h : i < j) :
      6 < |ratio (s+i)-ratio (s+j)| * 4^width m := by
    have hj' := mem_range.mp (mem_filter.mp hj).1
    apply separate_ratio (Nat.add_lt_add_left h s)
    refine le_trans ?_ hl
    have hp := logFactor_pos
    have he : ((s+j:ℕ):ℝ) ≤ 2*s := by exact_mod_cast (show s+j ≤ 2*s by omega)
    gcongr
    exact_mod_cast (show 0 < s+j by omega)
  have hs (i) (hi : i ∈ D) (j) (hj : j ∈ D) (h : i ≠ j) :
      6 < |ratio (s+i)-ratio (s+j)| * 4^width m := by
    rcases h.lt_or_gt with h|h
    · exact hu _ _ hj h
    rw [abs_sub_comm]
    exact hu _ _ hi h
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by positivity
  have hb := separated_records D (s+·) hs (z := (m:ℝ)⁻¹)
    (by positivity) (inv_le_one_of_one_le₀ hm₁)
  have hw : width m ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
    ((width_le m).trans (Nat.pow_le_pow_left (by decide) _))
  have he : (1+4*(m:ℝ)⁻¹)^(m+width m) ≤ exp 8 := by
    refine (pow_le_pow_left₀ (by positivity)
      (show 1+4*(m:ℝ)⁻¹ ≤ exp (4*(m:ℝ)⁻¹) by linarith [add_one_le_exp (4*(m:ℝ)⁻¹)]) _).trans ?_
    rw [← exp_natCast_mul,exp_le_exp,Nat.cast_add,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hp]
    linarith [(Nat.cast_le (α := ℝ)).mpr hw]
  rw [exp_add,← mul_assoc,← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,
    ← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (hb.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  intro a ha
  rw [← exp_log hp,← exp_neg,← exp_natCast_mul,exp_le_exp,log_exp]
  linarith [mul_le_mul_of_nonneg_right (mem_filter.mp ha).2 (log_nonneg hm₁)]

theorem vicinity_size (hn : n ≤ s) (hm : 0 < m) (hl : LongEnough s m) (T : ℝ) :
    ((vicinity s n m T).card:ℝ) ≤ 8 * exp (8 + (16*T+1)*log m) := by
  have hs : (vicinity s n m T).card ≤ (rare s n m T).card*(m+1) := by
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := rare s n m T) fun a _ =>
      show (Icc (a-m) a).card ≤ m+1 by rw [Nat.card_Icc]; omega)
  have he := Nat.cast_le (α := ℝ) |>.mpr hs
  push_cast at he
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine he.trans ((mul_le_mul (rare_size hn hm hl T) (by linarith : (m:ℝ)+1 ≤ 2*m)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [add_mul,one_mul,← add_assoc,exp_add (8+_),exp_log (by positivity)]
  ring

end

/-! ## Paying for individual light digits and whole heavy intervals -/
open scoped Classical

variable {Ω : Type} [Fintype Ω] {x : Ω → ℝ} {U : Finset ℕ}
  {s n l m : ℕ} {V R θ T P : ℝ}

namespace Law
variable (μ : Law Ω)

theorem traverse {e : ℕ → ℝ} (hm : 0 < m) (hpos : ∀ t, 0 ≤ e t)
    (hs : ∀ a, a+2*m ≤ n → ∃ b, a < b ∧ b ≤ n ∧
      ∑ t ∈ Ico a b, μ.inc x t ≤ μ.spent s x b - μ.spent s x a + ∑ t ∈ Ico a b, e t)
    {j : ℕ} (hj : j ≤ n) :
    ∑ t ∈ Ico j n, μ.inc x t ≤
      μ.spent s x n - μ.spent s x j + ∑ t ∈ Ico j n, e t + 10*m := by
  by_cases he : j+2*m ≤ n
  · obtain ⟨b,hb,hb',hu⟩ := hs j he
    have hi := traverse hm hpos hs hb'
    rw [← sum_Ico_consecutive _ hb.le hb',← sum_Ico_consecutive e hb.le hb']
    linarith only [hi,hu]
  have hl := sum_le_sum (s := Ico j n) fun t _ => μ.step x t
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hj] at hl
  have hu : (n:ℝ) < j+2*m := by exact_mod_cast not_le.mp he
  linarith [μ.spent_mono s x hj,sum_nonneg (s := Ico j n) fun t _ => hpos t]
termination_by n-j

theorem walk (x : Ω → ℝ) (s n : ℕ) (U : Finset ℕ)
    (hm : 0 < m) (ht : 4*T < m) (hθ : 0 < θ) (hp : 0 < P) (hb : 5/θ ≤ θ/P*T)
    (hz : ∀ a, tilted a (2*m) ≤ exp (powerCost (2*m))) (hc : 10^6*slack (2*m) ≤ P) :
    ∑ t ∈ range n, μ.inc x t ≤ μ.spent s x n +
      ((∑ t ∈ range n, μ.avg s x t)/10^6 +
      (∑ t ∈ range n, if t ∈ U then 2*θ else μ.inc x t) +
      (vicinity s n m T).card * (5:ℝ)) + 10*m := by
  let D := vicinity s n m T
  let f := fun t => if t ∈ U then 2*θ else μ.inc x t
  let e := fun t => μ.avg s x t/10^6 + f t + if t ∈ D then 5 else 0
  have hf (t) : 0 ≤ f t := by unfold f; split; positivity; exact μ.inc_nn x t
  have hg (t) : μ.avg s x t/10^6 ≤ e t := by
    unfold e
    split <;> linarith [hf t]
  have hpos (t) : 0 ≤ e t := (div_nonneg (μ.avg_nn s x t) (by positivity)).trans (hg t)
  have hs (a) (ha : a+2*m ≤ n) : ∃ b, a < b ∧ b ≤ n ∧
      ∑ t ∈ Ico a b, μ.inc x t ≤ μ.spent s x b - μ.spent s x a + ∑ t ∈ Ico a b, e t := by
    by_cases hu : (∑ t ∈ Ico a (a+2*m), μ.avg s x t) ≤ P
    · refine ⟨a+1,by omega,by omega,?_⟩
      have hh : μ.inc x a ≤ e a := by
        have hq := μ.avg_nn s x a
        by_cases hd : a ∈ D
        · rw [show e a = μ.avg s x a/10^6 + f a + 5 by simp [e,hd]]
          linarith [μ.step x a,hf a]
        have he := μ.light x hm ht (regular_of_far hm ha hd) hθ hp hb hu
        simp only [e,f,ite_eq_right hd]
        split <;> linarith
      simpa using hh.trans (le_add_of_nonneg_left
        (sub_nonneg.mpr (μ.spent_mono s x (Nat.le_succ a))))
    refine ⟨a+2*m,by omega,ha,(μ.local_cost s x a hz).trans (add_le_add le_rfl ?_)⟩
    have hh := sum_le_sum (s := Ico a (a+2*m)) fun t _ => hg t
    rw [← sum_div] at hh
    linarith only [not_le.mp hu,hc,hh]
  have he := μ.traverse hm hpos hs (Nat.zero_le n)
  simp only [Nat.Ico_zero_eq_range,spent_zero,sub_zero,e,sum_add_distrib,
    ← sum_div,← sum_filter,sum_const,nsmul_eq_mul] at he
  refine he.trans ?_
  unfold f D
  have hh : (range n).filter (· ∈ vicinity s n m T) ⊆ vicinity s n m T :=
    fun _ h => (mem_filter.mp h).2
  gcongr

end Law


namespace Selected
variable (h : Selected s l n V R x U)
include h

theorem flat : ∃ μ : Law Ω, 1001/1000*R ≤ μ.bits (tag n ∘ x) := by
  let μ := h.toFamily.law ∅
  have he (u) : μ.p u = (Fintype.card Ω:ℝ)⁻¹ := by
    simp [μ,Family.law,score,load]
  have ha := log_le_log (exp_pos _) h.size
  rw [log_exp] at ha
  refine ⟨μ,?_⟩
  rw [μ.bits_inj h.inj,← μ.mean_const (1001/1000*R)]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (μ.pos u).le
  rwa [he,log_inv,neg_neg]

theorem size_control (hr : 1000000 ≤ R) (hn : n ≤ s)
    (hm : 0 < m) (hl : LongEnough s m) (ht : 4*T < m)
    (hθ : 0 < θ) (hθ' : 10000*V*θ ≤ 1)
    (hp : 0 < P) (hb : 5/θ ≤ θ/P*T)
    (hz : ∀ a, tilted a (2*m) ≤ exp (powerCost (2*m))) (hc : 10^6*slack (2*m) ≤ P) :
    R ≤ 100000*exp (8 + (16*T+1)*log m) := by
  obtain ⟨μ,hh⟩ := h.flat
  have hw := μ.walk x s n U hm ht hθ hp hb hz hc
  rw [μ.inc_all h.first] at hw
  have hs : μ.spent s x n ≤ R+1 := μ.mean_le h.cheap
  have he : (m:ℝ) ≤ exp (8 + (16*T+1)*log m) := by
    have ht' : 0 ≤ T := nonneg_of_mul_nonneg_right
      ((by positivity : 0 ≤ 5/θ).trans hb) (by positivity)
    apply (log_le_iff_le_exp (by positivity)).mp
    linarith [mul_nonneg ht' (log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm))]
  have hu := h.site_cost μ (show 0 ≤ 2*θ by positivity)
  linarith only [hw,hh,hs,he,hu,hr,h.charges μ,vicinity_size hn hm hl T,
    mul_le_mul_of_nonneg_right hθ' (zero_le_one.trans h.pos)]

end Selected

end Erdos125.Scan
