module

public import Solution.Entropy

/-! # Recovering omitted digits from a sum -/

@[expose] public section
noncomputable section
namespace Erdos125.Scan
open Finset Real

/-! ## Information increments when prefixes are revealed -/

section
open scoped Classical

variable {Ω α β γ : Type} [Fintype Ω] {k n a b : ℕ}

omit [Fintype Ω] in
theorem Kraft.decode {T : Finset Ω} {X : Ω → α} {Y : Ω → β} {c : Ω → ℝ}
    (h : Kraft T X c) (he : ∀ u ∈ T, ∀ v ∈ T, X u = X v → Y u = Y v) : Kraft T Y c :=
  fun U hu hi => h U hu (fun _ ha _ hb e => hi ha hb (he _ (hu ha) _ (hu hb) e))

namespace Law
variable (μ : Law Ω)

theorem with_side (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : ∀ u v, Y u = Y v → X u = X v) :
    μ.bits (fun u => (Z u,Y u)) ≤ μ.bits (fun u => (Z u,X u)) + (μ.bits Y - μ.bits X) := by
  have hc (T : Finset Ω) (ht : Fixed T (fun u => (Z u,X u))) :
      Kraft T Y (fun u => μ.info Y u - μ.info X u) := by
    intro U hu hi
    by_cases he : U.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp he]
    obtain ⟨v,hv⟩ := he
    have hf (u) (hu' : u ∈ U) : X u = X v := congrArg Prod.snd (ht u (hu hu') v (hu hv))
    have hm : ∑ u ∈ U, μ.mass Y (Y u) ≤ μ.mass X (X v) := by
      rw [← sum_image (f := μ.mass Y) hi]
      let V := univ.filter (fun u => X u = X v)
      change _ ≤ ∑ u ∈ V, μ.p u
      have he : U.image Y ⊆ V.image Y :=
        image_mono Y (fun u hh => mem_filter.mpr ⟨mem_univ _,hf u hh⟩)
      rw [← sum_fiberwise_of_maps_to (fun u hv => mem_image_of_mem Y hv :
        ∀ u ∈ V, Y u ∈ V.image Y)]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sum_nonneg
        fun u _ => (μ.pos u).le))
      refine sum_le_sum fun y hy => ?_
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => (μ.pos u).le)
      intro u hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h u w (mem_filter.mp hh).2).trans
        (hf w hw)⟩,(mem_filter.mp hh).2⟩
    rw [← div_le_one (μ.mass_pos X v),sum_div] at hm
    refine le_trans (sum_le_sum ?_) hm
    intro u hu
    simp only [info,neg_sub,neg_sub_neg,hf u hu,exp_sub,exp_log (μ.mass_pos _ _),le_refl]
  have he := μ.conditional (X := fun u => (Z u,X u)) (Y := fun u => (Z u,Y u))
    (c := fun u => μ.info Y u - μ.info X u) fun T ht =>
      (hc T ht).decode fun u hu v hv e => Prod.ext ((Prod.mk.inj (ht u hu v hv)).1) e
  simpa only [bits,mul_sub,sum_sub_distrib] using he

theorem copied (X : Ω → α) (k : ℕ) :
    (μ.copies k).bits (fun a i => X (a i)) = k*μ.bits X := by
  have he (a : Fin k → Ω) :
      (μ.copies k).mass (fun a i => X (a i)) (fun i => X (a i)) = ∏ i, μ.mass X (X (a i)) := by
    unfold mass
    simp_rw [sum_filter]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [copies,prod_ite_zero,funext_iff,mem_univ,forall_true_left]
  have hh (a : Fin k → Ω) : (μ.copies k).info (fun a i => X (a i)) a = ∑ i, μ.info X (a i) := by
    rw [info,he,log_prod (fun i _ => (μ.mass_pos X _).ne')]
    simp [info]
  simp only [bits,hh]
  exact μ.aggregate k (μ.info X)

def inc (x : Ω → ℝ) (t : ℕ) := μ.bits (tag (t+1) ∘ x) - μ.bits (tag t ∘ x)
def avg (s : ℕ) (x : Ω → ℝ) (t : ℕ) := ∑ u, μ.p u * toll s (x u) t

theorem avg_nn (s : ℕ) (x : Ω → ℝ) (t) : 0 ≤ μ.avg s x t :=
  sum_nonneg fun u _ => mul_nonneg (μ.pos u).le (toll_nn ..)

theorem avg_sum (s : ℕ) (x : Ω → ℝ) (U : Finset ℕ) :
    ∑ t ∈ U, μ.avg s x t = ∑ u, μ.p u * load s U (x u) := by
  unfold avg load
  rw [sum_comm]
  simp_rw [mul_sum]

theorem inc_nn (x : Ω → ℝ) (t) : 0 ≤ μ.inc x t :=
  sub_nonneg.mpr (μ.bits_mono fun _ _ => tag_prefix (Nat.le_succ _))

theorem inc_sum (x : Ω → ℝ) (hab : a ≤ b) :
    ∑ t ∈ Ico a b, μ.inc x t = μ.bits (tag b ∘ x) - μ.bits (tag a ∘ x) :=
  sum_Ico_sub (fun t => μ.bits (tag t ∘ x)) hab

theorem inc_all {x : Ω → ℝ} (h : Fixed univ (tag 0 ∘ x)) (n : ℕ) :
    ∑ t ∈ range n, μ.inc x t = μ.bits (tag n ∘ x) := by
  simpa [μ.bits_fixed h] using μ.inc_sum x (Nat.zero_le n)

end Law

end

/-! ## Locating hidden digits of a sum

If a nonzero digit is invisible in the rounded sum, a second sample
must contribute at that site. Products of costs from different
samples pay for this ambiguity.
-/

section
open scoped Classical

variable {Ω : Type} {s t n k : ℕ} {x : Ω → ℝ}

def symbol (s t : ℕ) (x : ℝ) := (correction 3 (tern t x),correction 4 (quat s t x))

def side (s t : ℕ) (x : Ω → ℝ) (a : Fin k → Ω) (j : Fin k) := symbol s t (x (a j))

theorem site_card (s t : ℕ) (x : Ω → ℝ) (T : Finset (Fin k → Ω))
    (hi : Set.InjOn (side (k := k) s t x) ↑T) : (T.card:ℝ) ≤ exp (25*k) := by
  let I := Icc (-2:ℤ) 2
  have he : T.image (side s t x) ⊆ Fintype.piFinset (fun _ => I ×ˢ I) := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_product.mpr
      ⟨correction_mem (by decide) _,correction_mem le_rfl _⟩
  have hc := card_le_card he
  rw [card_image_of_injOn hi,Fintype.card_piFinset,prod_const,card_product,card_univ,
    Fintype.card_fin,show I.card = 5 by decide] at hc
  rw [mul_comm,exp_natCast_mul]
  exact (Nat.cast_le.mpr hc).trans (by push_cast; gcongr; linarith [add_one_le_exp 25])

theorem close_toll {u v : ℝ} (ht : t+5 ≤ n) (he : tag n u = tag n v) (s : ℕ) :
    toll s u t ≤ 1/32 + toll s v t := by
  have h : |tern t u - tern t v| ≤ 1/64 := by
    rw [tern,tern,← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^t)]
    have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 3) ht) (abs_nonneg (u-v))).trans (tag_close he)
    rw [pow_add] at hh
    linarith
  have h' : |quat s t u - quat s t v| ≤ 1/64 := by
    unfold quat
    split
    · have he : ratio s * 4^span s t / 3^t * (tern t u - tern t v) =
          ratio s*u*4^span s t - ratio s*v*4^span s t := by unfold tern; field_simp
      rw [← he,ratio_shift,abs_mul,abs_of_pos (by linarith [(ratio_bounds (s+t)).1] :
        0 < ratio (s+t))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ratio_bounds _).2).trans h
    norm_num
  unfold toll
  linarith [res_lip (tern t u) (tern t v),res_lip (quat s t u) (quat s t v)]

def crossCost (f : Ω → ℝ) (a : Fin k → Ω) :=
  ∑ i, ∑ j ∈ univ.erase i, f (a i)*f (a j)

theorem cross_nn {f : Ω → ℝ} (hf : ∀ u, 0 ≤ f u) (a : Fin k → Ω) :
    0 ≤ crossCost f a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hf _) (hf _)

theorem hidden {a : Fin k → Ω} (he : side s t x a ≠ 0)
    (ha : toll s (input x a) t < 1/16) :
    1/8 ≤ ∑ i, toll s (x (a i)) t ∧
    1/128 ≤ crossCost (fun u => toll s (x u) t) a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have h₁ : 1/8 ≤ toll s (x (a i)) t := by
    by_contra! h
    unfold toll at h
    exact hi (Prod.ext (res_small (by decide : 3 ≤ 4)
      (show residue (tern t (x (a i))) < 1/8 by linarith [res_nn (quat s t (x (a i)))]))
      (res_small le_rfl (by linarith [res_nn (tern t (x (a i)))])))
  let y := fun j => x (a j)
  let T := univ.erase i
  have h₂ : 1/16 ≤ ∑ j ∈ T, toll s (y j) t := by
    have h := toll_sub s t (input x a) (∑ j ∈ T, y j)
    rw [show input x a - ∑ j ∈ T, y j = x (a i) from
      sub_eq_iff_eq_add.mpr (add_sum_erase univ y (mem_univ i)).symm] at h
    linarith [toll_sum s t T y]
  refine ⟨h₁.trans (single_le_sum (f := fun j => toll s (x (a j)) t)
    (fun _ _ => toll_nn ..) (mem_univ i)),?_⟩
  have hu := mul_le_mul h₁ h₂ (by norm_num) (toll_nn ..)
  rw [mul_sum] at hu
  exact (by norm_num : (1:ℝ)/128 ≤ 1/8*(1/16)).trans (hu.trans
    (single_le_sum (f := fun i => ∑ j ∈ univ.erase i, toll s (x (a i)) t*toll s (x (a j)) t)
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (toll_nn ..) (toll_nn ..)) (mem_univ i)))

variable [Fintype Ω]

theorem Law.cross (μ : Law Ω) (k : ℕ) (f : Ω → ℝ) :
    (∑ a, (μ.copies k).p a * crossCost f a) ≤ k^2 * (∑ u, μ.p u * f u)^2 := by
  simp only [crossCost,mul_sum]
  rw [sum_comm]
  have hh (i : Fin k) : (∑ a, ∑ j ∈ univ.erase i, (μ.copies k).p a * (f (a i)*f (a j))) ≤
      k * (∑ u, μ.p u * f u)^2 := by
    rw [sum_comm]
    have he (j) (hj : j ∈ univ.erase i) := μ.pair (mem_erase.mp hj).1.symm f
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_univ _).trans_eq (Fintype.card_fin k))) (sq_nonneg _)
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end

/-! ## Sending the individual digits at a set of sites -/

section
open scoped Classical

variable {Ω : Type} {k n t s : ℕ} {x : Ω → ℝ}

private theorem rare_code {T : Finset (Fin k → Ω)} {c : (Fin k → Ω) → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hc : ∀ a, q ≤ c a)
    (hh : ∀ a ∈ T, side s t x a ≠ 0 → 0 < q ∧ q+25*k+1/q ≤ c a) :
    Kraft T (side s t x) c := by
  intro U hu hi
  let E := U.filter fun a => side s t x a = 0
  let F := U.filter fun a => ¬ side s t x a = 0
  have he : E.card ≤ 1 := card_le_one.mpr fun _ ha _ hb =>
    hi (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h₀ : ∑ a ∈ E, exp (-c a) ≤ exp (-q) := by
    refine (sum_le_sum fun a _ => exp_le_exp.mpr (neg_le_neg (hc a))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (exp_pos _).le (by exact_mod_cast he)
  have h₁ : ∑ a ∈ F, exp (-c a) ≤ exp (-q) * q := by
    by_cases hf : F.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hf,sum_empty]; positivity
    have hb (a) (ha : a ∈ F) := hh a (hu (mem_filter.mp ha).1) (mem_filter.mp ha).2
    obtain ⟨a,ha⟩ := hf
    have hq' := (hb _ ha).1
    have hi' := hi.mono (show (F:Set (Fin k → Ω)) ⊆ U from filter_subset _ _)
    refine (sum_le_sum fun a ha => exp_le_exp.mpr (neg_le_neg (hb a ha).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (site_card s t x F hi') (exp_pos _).le).trans ?_
    rw [← exp_add,show 25*(k:ℝ)+ -(q+25*k+1/q) = -q + -(1/q) by ring,exp_add,exp_neg (1/q)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [inv_le_comm₀ (exp_pos _) hq']
    linarith [add_one_le_exp (1/q),one_div q]
  rw [← sum_filter_add_sum_filter_not U (fun a => side s t x a = 0)]
  exact (add_le_add h₀ h₁).trans (by
    rw [← mul_one (exp (-q)),mul_assoc,one_mul,← mul_add,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp q])

variable [Fintype Ω] (μ : Law Ω)

def siteCost (s t : ℕ) (x : Ω → ℝ) (a : Fin k → Ω) :=
  μ.avg s x t + 800*k*(∑ i, toll s (x (a i)) t) +
    (128/μ.avg s x t)*crossCost (fun u => toll s (x u) t) a

theorem site_code (ht : t+5 ≤ n) (s : ℕ) {T : Finset (Fin k → Ω)}
    (he : Fixed T (tag n ∘ input x)) : Kraft T (side s t x) (siteCost μ s t x) := by
  let f := fun u => toll s (x u) t
  let q := μ.avg s x t
  have hq : 0 ≤ q := μ.avg_nn ..
  have hf (u) : 0 ≤ f u := toll_nn ..
  have hp (a : Fin k → Ω) : 0 ≤ 128/q * crossCost f a :=
    mul_nonneg (by positivity) (cross_nn hf a)
  have hh (a : Fin k → Ω) : q ≤ siteCost μ s t x a := by
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) (hp a)
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => toll_nn ..)
  by_cases hm : ∃ a ∈ T, 1/16 ≤ toll s (input x a) t
  · obtain ⟨a,ha,hm⟩ := hm
    have hc : Kraft T (side s t x) (fun _ => 25*k) :=
      kraft_card (fun U _ => site_card s t x U)
    refine hc.weaken (Subset.refl _) ?_
    intro b hb
    have hu := close_toll ht (show tag n (input x a) = tag n (input x b) from he a ha b hb) s
    have hl : 1/32 ≤ ∑ i, f (b i) := by
      refine le_trans ?_ (toll_sum s t univ (fun i => x (b i)))
      unfold input at hu hm
      linarith
    change _ ≤ q + 800*k*(∑ i, f (b i)) + 128/q*crossCost f b
    linarith only [hp b,hq,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]
  refine rare_code hq hh ?_
  intro a ha he
  obtain ⟨h₁,h₂⟩ := hidden he (lt_of_not_ge fun h => hm ⟨a,ha,h⟩)
  have hq' : 0 < q := by
    obtain ⟨i,hi⟩ := exists_ne_zero_of_sum_ne_zero (by
      exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) h₁))
    exact (mul_pos (μ.pos (a i)) (lt_of_le_of_ne (hf _) hi.2.symm)).trans_le
      (single_le_sum (f := fun u => μ.p u*f u) (fun u _ => mul_nonneg (μ.pos _).le (hf u))
        (mem_univ _))
  refine ⟨hq',add_le_add ?_ ?_⟩
  · exact add_le_add le_rfl (by
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)])
  exact le_trans (by field_simp; norm_num : 1/q ≤ (128/q)*(1/128))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem site_mean (s t : ℕ) (x : Ω → ℝ) (k : ℕ) :
    ∑ a, (μ.copies k).p a * siteCost μ s t x a ≤ (1+928*(k:ℝ)^2)*μ.avg s x t := by
  let q := μ.avg s x t
  have hq : 0 ≤ q := μ.avg_nn ..
  let f := fun u => toll s (x u) t
  simp only [siteCost,mul_add ((μ.copies k).p _),sum_add_distrib,Law.mean_const]
  have he (g : (Fin k → Ω) → ℝ) (b : ℝ) :
      ∑ a, (μ.copies k).p a * (b*g a) = b * ∑ a, (μ.copies k).p a*g a := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [he (fun a => ∑ i, f (a i)) (800*k),μ.aggregate,he (crossCost f) (128/q)]
  have hh := mul_le_mul_of_nonneg_left (μ.cross k f) (by positivity : 0 ≤ 128/q)
  change _ ≤ 128/q*(k^2*q^2) at hh
  have hq' : 128/q*(k^2*q^2) = 128*k^2*q := by
    rcases hq.eq_or_lt with h|h
    · rw [← h]; ring
    field_simp
  unfold q f at *
  unfold Law.avg at *
  linarith only [hh,hq']

end

/-! ## How much entropy can be recovered from following digits? -/

section
open scoped Classical

def Recovers (s : ℕ) (A B : Finset ℕ) := ∀ t ∈ A, ∀ x y : ℝ,
  tag t x = tag t y → (∀ j ∈ B, symbol s j x = symbol s j y) → tag (t+1) x = tag (t+1) y

variable {s n t k : ℕ} {A B : Finset ℕ} {Ω : Type} {x : Ω → ℝ}

def message (s n : ℕ) (B : Finset ℕ) (x : Ω → ℝ) (a : Fin k → Ω) :=
  (tag n (input x a),fun j : ↥B => side s j.val x a)

private theorem message_eq {a b : Fin k → Ω} :
    message s n B x a = message s n B x b ↔
      tag n (input x a) = tag n (input x b) ∧ ∀ j ∈ B, side s j x a = side s j x b := by
  simp only [message,Prod.mk.injEq,funext_iff,Subtype.forall]

variable [Fintype Ω] (μ : Law Ω)

theorem message_bound (hb : ∀ j ∈ B, j+5 ≤ n) (s k : ℕ) (x : Ω → ℝ) :
    (μ.copies k).bits (message s n B x) ≤ (μ.copies k).bits (tag n ∘ input x) +
      (1+928*(k:ℝ)^2)*∑ j ∈ B, μ.avg s x j := by
  induction B using Finset.induction_on with
  | empty =>
    rw [sum_empty,mul_zero,add_zero]
    exact (μ.copies k).bits_mono fun _ _ e => message_eq.mpr ⟨e,by simp⟩
  | @insert t B ht ih =>
    have hh := ih (fun j hj => hb _ (mem_insert_of_mem hj))
    have he : (μ.copies k).bits (message s n (insert t B) x) ≤
        (μ.copies k).bits (message s n B x) + ∑ a, (μ.copies k).p a * siteCost μ s t x a := by
      refine (μ.copies k).conditional fun T hf => ?_
      have hg (u) (hu : u ∈ T) (v) (hv : v ∈ T) := message_eq.mp (hf u hu v hv)
      refine (site_code μ (hb t (mem_insert_self ..)) s (x := x)
        (fun u hu v hv => (hg u hu v hv).1)).decode ?_
      intro a ha b hb he
      refine message_eq.mpr ⟨(hg a ha b hb).1,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact he
      exact (hg a ha b hb).2 j hj
    rw [sum_insert ht,mul_add]
    linarith only [he,hh,site_mean μ s t x k]

theorem recovered_entropy (hr : Recovers s A B) (ha : A ⊆ range n)
    (hb : ∀ j ∈ B, j+5 ≤ n) (h₀ : Fixed univ (tag 0 ∘ x)) {R : ℝ} (hk : 1 ≤ k)
    (he : (μ.copies k).bits (tag n ∘ input x) ≤ R*k) :
    ∑ t ∈ A, μ.inc x t ≤ R + (1+928*(k:ℝ)^2)*∑ j ∈ B, μ.avg s x j := by
  let Z := message (k := k) s n B x
  let Y := fun t (a : Fin k → Ω) i => tag t (x (a i))
  let ν := μ.copies k
  let J := fun t => ν.bits (fun a => (Z a,Y t a))
  have hs (t : ℕ) (_ : t ∈ range n) :
      J (t+1) - J t ≤ if t ∈ A then 0 else k * μ.inc x t := by
    split
    next ht =>
      apply sub_nonpos.mpr
      apply ν.bits_mono
      intro a b he
      obtain ⟨hz,hy⟩ := Prod.mk.inj he
      exact Prod.ext hz (funext fun i => hr _ ht _ _ (congrFun hy i)
        (fun j hj => congrFun ((message_eq.mp hz).2 j hj) i))
    have h := ν.with_side (Y t) (Y (t+1)) Z
      (fun a b he => funext fun i => tag_prefix (Nat.le_succ _) (congrFun he i))
    have hm (t) : ν.bits (Y t) = k*μ.bits (tag t ∘ x) := μ.copied (tag t ∘ x) k
    rw [hm,hm] at h
    unfold J Law.inc
    linarith
  have hj := sum_le_sum hs
  simp only [show ∀ t, (if t ∈ A then (0:ℝ) else k * μ.inc x t) =
    if t ∉ A then k * μ.inc x t else 0 by intro t; split_ifs <;> simp_all] at hj
  rw [sum_range_sub,← sum_filter,← mul_sum,show (range n).filter (fun t => t ∉ A) =
      range n \ A by ext; simp,sum_sdiff_eq_sub ha,μ.inc_all h₀] at hj
  have hu : J 0 ≤ ν.bits Z :=
    ν.bits_mono fun a b e => Prod.ext e (funext fun i => h₀ (a i) (mem_univ _) (b i) (mem_univ _))
  have hl : k * μ.bits (tag n ∘ x) ≤ J n :=
    (μ.copied (tag n ∘ x) k).symm.le.trans (ν.bits_mono (fun _ _ e => (Prod.mk.inj e).2))
  have hmsg : ν.bits Z ≤ R*k + (1+928*(k:ℝ)^2)*∑ j ∈ B, μ.avg s x j :=
    (message_bound μ hb s k x).trans (add_le_add he le_rfl)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq := le_mul_of_one_le_left (mul_nonneg (by positivity : 0 ≤ 1+928*(k:ℝ)^2)
    (sum_nonneg (s := B) fun t _ => μ.avg_nn s x t)) hk'
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hk')
  linarith only [hu,hl,hj,hmsg,hq]

end

/-! ## Equal following digits force a very accurate rational approximation -/

variable {n s m v : ℕ} {x y : ℝ}

theorem span_covers {v w j s : ℕ} (hl : span s v ≤ j) (hu : j < span s w) :
    ∃ t ∈ Ico v w, span s t = j ∧ span s t < span s (t+1) := by
  induction w with
  | zero => simp [span] at hu
  | succ w ih =>
    rcases lt_or_ge j (span s w) with h|h
    · obtain ⟨t,ht,he⟩ := ih h
      exact ⟨t,Ico_subset_Ico_right (Nat.le_succ w) ht,he⟩
    have hw : v ≤ w := by
      by_contra! hh
      exact hu.not_ge ((span_mono s hh).trans hl)
    have he : j < span s (w+1) := hu
    exact ⟨w,mem_Ico.mpr ⟨hw,Nat.lt_succ_self _⟩,by have := span_step s w; omega,by omega⟩

theorem fourth_phase (s v : ℕ) (x : ℝ) :
    ratio (s+v)*tern v x = ratio s*x*4^span s v := by
  rw [← ratio_shift,tern]
  field_simp

theorem following (h : ∀ t ∈ Ico v (v+m), symbol s t x = symbol s t y) :
    let X := tern v x
    let Y := tern v y
    let r := ratio (s+v)
    |(X - round X) - (Y - round Y)| * 3^m ≤ 1 ∧
    |(r*X - round (r*X)) - (r*Y - round (r*Y))| * 3^m ≤ 4 := by
  intro X Y r
  have h₁ : code 3 m X = code 3 m Y := by
    ext j
    have hh := (Prod.mk.inj (h (v+j.val) (mem_Ico.mpr ⟨by omega,by omega⟩))).1
    simpa [code,X,Y,tern,pow_add,mul_assoc] using hh
  have h₂ : code 4 (span (s+v) m) (r*X) = code 4 (span (s+v) m) (r*Y) := by
    ext j
    obtain ⟨t,ht,he,ha⟩ := span_covers (Nat.le_add_right (span s v) j.val)
      (by rw [span_add]; omega : span s v+j.val < span s (v+m))
    have hh := (Prod.mk.inj (h t ht)).2
    simp only [quat,ite_eq_left ha] at hh
    simp only [he,pow_add,← mul_assoc] at hh
    simp only [code,X,Y,r,fourth_phase,Nat.cast_ofNat]
    exact hh
  have hw : (3:ℝ)^m ≤ 4*4^span (s+v) m := by
    have hp := (lt_div_iff₀ (by positivity : 0 < (3:ℝ)^m)).mp
      ((ratio_bounds (s+v+m)).1.trans_eq (ratio_shift (s+v) m).symm)
    linarith [mul_le_mul_of_nonneg_right (ratio_bounds (s+v)).2
      (by positivity : 0 ≤ (4:ℝ)^span (s+v) m)]
  have ht := code_separates h₂
  push_cast at ht
  refine ⟨by simpa using code_separates h₁,?_⟩
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ?_
  linarith

def buffer (s : ℕ) := ⌈10*gapFactor s⌉₊ + 10

theorem buffer_lower (s : ℕ) : 10*gapFactor s + 10 ≤ (buffer s:ℝ) := by
  rw [buffer,Nat.cast_add]; push_cast
  linarith [Nat.le_ceil (10*gapFactor s)]

private theorem exclusion {a T : ℕ} {u w : ℤ} (ht : 0 < T) (hs : 2*T+2 < s)
    (ha : a ≤ s) (hu : |(u:ℝ)| ≤ (3:ℝ)^(2*T)+1)
    (hw : |ratio (s+a)*u - w| * 3^(buffer s*T) ≤ 5) : u = 0 := by
  by_contra hn
  let m := buffer s*T
  let i := s+a
  let r := ratio i
  have hi : 1/4 < r ∧ r ≤ 1 := ratio_bounds i
  have h₁ : 1 ≤ (u.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have he : |r*(u.natAbs:ℝ)-w.natAbs| * 3^m ≤ 5 := by
    rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_natAbs,Int.cast_abs,← abs_of_pos (by linarith : 0 < r),← abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le _ _) (by positivity)).trans hw
  have hm : 4 ≤ m := by
    have : 10 ≤ buffer s := Nat.le_add_left _ _
    exact le_trans (by omega) (Nat.le_mul_of_pos_right (buffer s) ht)
  have hlow : 81 ≤ (3:ℝ)^m := by simpa [show (3:ℝ)^4 = 81 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hm
  have hsmall : |r*(u.natAbs:ℝ)-w.natAbs| ≤ 1/8 := by
    nlinarith [abs_nonneg (r*(u.natAbs:ℝ)-w.natAbs)]
  have hw₀ : 0 < w.natAbs := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    nlinarith [(abs_le.mp hsmall).2]
  have hu' : (u.natAbs:ℝ) ≤ (3:ℝ)^(2*T)+1 := by rwa [Nat.cast_natAbs,Int.cast_abs]
  have hbig := one_le_pow₀ (n := 2*T) (by norm_num : (1:ℝ) ≤ 3)
  have hu₂ : u.natAbs ≤ 3^(2*T+2) := by
    exact_mod_cast (show (u.natAbs:ℝ) ≤ (3:ℝ)^(2*T+2) by rw [pow_add]; linarith)
  have hw₂ : w.natAbs ≤ 3^(2*T+2) := by
    exact_mod_cast (show (w.natAbs:ℝ) ≤ (3:ℝ)^(2*T+2) by
      rw [pow_add]; nlinarith [(abs_le.mp hsmall).1])
  have hb : |r*(u.natAbs/(w.natAbs:ℝ)) - 1| * 3^(m-1) ≤ 4 := by
    have hp : (1:ℝ) ≤ w.natAbs := by exact_mod_cast hw₀
    have hp' : 0 < (w.natAbs:ℝ) := by linarith
    rw [← mul_div_assoc,div_sub_one hp'.ne',abs_div,abs_of_pos hp',div_mul_eq_mul_div,div_le_iff₀ hp']
    rw [show (3:ℝ)^m = 3^(m-1)*3 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at he
    linarith
  let L := 2*T+1
  have hgap := approximation_gap (l := L) (n := L+(m-1)) (s := s)
    (Nat.le_add_right ..)
    (show width i ≤ i from (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
      ((width_le i).trans (Nat.pow_le_pow_left (by decide) _)))
    (by unfold i; omega) (by unfold i; omega) (Int.natAbs_pos.mpr hn) hw₀ hu₂ hw₂
    (hu₂.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold i; omega)))
    (by rw [Nat.add_sub_cancel_left]; exact hb)
  have hm₁ : m ≤ L+(m-1) := by unfold L; omega
  have hx := Nat.cast_le (α := ℝ) |>.mpr hm₁
  unfold L at hgap
  push_cast at hgap
  change (↑(buffer s*T:ℕ):ℝ) ≤ _ at hx
  unfold L at hx
  push_cast at hx
  have hu₃ : (1:ℝ) ≤ T := by exact_mod_cast ht
  nlinarith [gapFactor_ge (by omega : 0 < s),buffer_lower s]

theorem follow_recover {a T : ℕ} (ht : 0 < T) (hs : 2*T+2 < s) (hv : v ≤ s)
    (hav : a ≤ v) (hsize : v ≤ a + 2*T) (h₀ : tag a x = tag a y)
    (h : ∀ j ∈ Ico v (v+buffer s*T), symbol s j x = symbol s j y) :
    tag v x = tag v y := by
  let u := tag v x - tag v y
  let r := ratio (s+v)
  let w := round (r*tern v x) - round (r*tern v y)
  let p := tern v x - tern v y
  let Q : ℝ := 3^(buffer s*T)
  obtain ⟨h₁,h₂⟩ := following h
  have hu : |p-u| * Q ≤ 1 := by
    rw [show p-(u:ℝ) = (tern v x - round (tern v x))-(tern v y - round (tern v y)) by
      unfold p u tag; push_cast; ring]
    exact h₁
  have hw : |r*p-w| * Q ≤ 4 := by
    rw [show r*p-(w:ℝ) = (r*tern v x - round (r*tern v x)) -
          (r*tern v y - round (r*tern v y)) by unfold p w; push_cast; ring]
    exact h₂
  have hp : |p| ≤ 3^(2*T) := by
    rw [show p = (x-y)*3^v by unfold p tern; ring,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^v)]
    have h' := mul_le_mul_of_nonneg_right (tag_close h₀) (by positivity : 0 ≤ (3:ℝ)^(v-a))
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hav,one_mul] at h'
    exact h'.trans (pow_le_pow_right₀ (by norm_num) (by omega : v-a ≤ 2*T))
  apply sub_eq_zero.mp
  apply exclusion ht hs hv (u := u) (w := w)
  · have hq : 1 ≤ Q := one_le_pow₀ (by norm_num)
    have he := (le_mul_of_one_le_right (abs_nonneg _) hq).trans hu
    linarith [abs_sub_le (u:ℝ) p 0,abs_sub_comm (u:ℝ) p,abs_sub_comm p (u:ℝ),
      show |(u:ℝ)-0| = |(u:ℝ)| by simp,show |p-0| = |p| by simp]
  have hr : 0 < r := by unfold r; linarith [(ratio_bounds (s+v)).1]
  have hh := abs_sub_le (r*u) (r*p) w
  rw [← mul_sub,abs_mul,abs_of_pos hr,abs_sub_comm (u:ℝ) p] at hh
  change |r*u-w| * Q ≤ 5
  have he := mul_le_of_le_one_left (abs_nonneg (p-u)) (show r ≤ 1 from (ratio_bounds _).2)
  have hg := hh.trans (add_le_add he le_rfl)
  linarith only [hu,hw,mul_le_mul_of_nonneg_right hg (by unfold Q; positivity : 0 ≤ Q)]

end Erdos125.Scan
