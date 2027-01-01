module

public import Solution.DigitCosts
public import Solution.Logarithms

/-! # Minimum changes and separation of records -/

@[expose] public section
noncomputable section
namespace Erdos125
open Finset Real

/-! ## How long can both bases go without a correction? -/

theorem aligned_ratio {s l n a : ℕ} (hl : 3 ≤ l) (hn : l ≤ n)
    (ha : a ∈ nodes n) (h : Aligned s l n a) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ 3^l ∧ v ≤ 3^(l+1) ∧
      |ratio (s+l) * (u/v) - 1| * 3^(n-l) ≤ 4 := by
  obtain ⟨u,v,hu,hv⟩ := h
  have ht : (3:ℝ)^l * 3^(n-l) = 3^n := by rw [← pow_add, Nat.add_sub_of_le hn]
  have hp : 1 ≤ (3:ℝ)^(n-l) := one_le_pow₀ (by norm_num)
  have ha' := mem_Ico.mp ha
  have hlo : (3:ℝ)^n ≤ 3*a := by
    have h₁ := Nat.mul_le_mul_left 3 ha'.1
    rw [← pow_succ', Nat.sub_add_cancel (by omega)] at h₁
    exact_mod_cast h₁
  have hhi : (a:ℝ)+1 ≤ 3^n := by exact_mod_cast ha'.2
  have h₁ : 8 ≤ (u:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^(n-l))
    have hw := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hl) (by positivity : 0 ≤ (3:ℝ)^(n-l))
    linarith [(abs_le.mp hu).2]
  have h₂ : (u:ℝ) ≤ 3^l := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^(n-l))
    linarith [(abs_le.mp hu).1]
  let F : ℝ := 4^(span s n - span s l)
  have hf : 1 ≤ F := one_le_pow₀ (by norm_num)
  have he : ratio (s+n) * 3^(n-l) = ratio (s+l) * F := by
    have hspan : span s n - span s l = span (s+l) (n-l) := by
      have hw : width s ≤ width (s+l) :=
        Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (by omega))
      unfold span
      rw [Nat.add_assoc, Nat.add_sub_of_le hn]
      omega
    unfold F
    rw [hspan]
    have e := ratio_shift (s+l) (n-l)
    rw [Nat.add_assoc, Nat.add_sub_of_le hn, div_eq_iff (by positivity)] at e
    exact e.symm
  have herr : |ratio (s+l)*u - v| * F ≤ 1 := by
    rw [← abs_of_pos (by linarith : 0 < F), ← abs_mul, sub_mul, mul_right_comm, ← he, mul_assoc,
      mul_comm ((3:ℝ)^(n-l))]
    exact hv
  have hd := (le_mul_of_one_le_right (abs_nonneg _) hf).trans herr
  have hs := ratio_bounds (s+l)
  have h₃ : 1 ≤ (v:ℝ) := by nlinarith [(abs_le.mp hd).2]
  have h₄ : (v:ℝ) ≤ 3^(l+1) := by
    rw [pow_succ]
    nlinarith [(abs_le.mp hd).1]
  obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u by exact_mod_cast (by linarith : (0:ℝ) ≤ u))
  obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v by exact_mod_cast (by linarith : (0:ℝ) ≤ v))
  push_cast at *
  refine ⟨u,v,by exact_mod_cast (by linarith : (0:ℝ) < u), by exact_mod_cast h₃,
    by exact_mod_cast h₂,by exact_mod_cast h₄,?_⟩
  have hscale : (3:ℝ)^(n-l) ≤ 4*F := by
    nlinarith [mul_le_mul_of_nonneg_right (ratio_bounds (s+n)).1.le (by positivity : 0 ≤ (3:ℝ)^(n-l)),
      mul_le_mul_of_nonneg_right hs.2 (by linarith : 0 ≤ F)]
  have hv' : 0 < (v:ℝ) := by linarith
  rw [← mul_div_assoc, div_sub_one hv'.ne', abs_div, abs_of_pos hv', div_mul_eq_mul_div,
    div_le_iff₀ hv']
  linarith [mul_le_mul_of_nonneg_left hscale (abs_nonneg (ratio (s+l)*u-v))]

def gapFactor (s : ℕ) := 8 + 4*logFactor*(1 + log (2*s))

theorem gapFactor_ge {s : ℕ} (hs : 0 < s) : 1 ≤ gapFactor s := by
  have h : 0 ≤ log (2*s) := log_nonneg (by linarith [show (1:ℝ) ≤ s by exact_mod_cast hs])
  unfold gapFactor
  nlinarith [logFactor_pos]

theorem approximation_gap {s l n u v p q : ℕ} (hn : l ≤ n)
    (hw : p ≤ q) (hq : 0 < q) (hq₀ : q ≤ 2*s)
    (hu : 0 < u) (hv : 0 < v) (hu' : u ≤ 3^(l+1)) (hv' : v ≤ 3^(l+1))
    (ht : u < 3^q) (he : |(4:ℝ)^p / 3^q * (u/v) - 1| * 3^(n-l) ≤ 4) :
    (n:ℝ)+1 ≤ gapFactor s * (l+1) := by
  have hne := power_ratio_ne (p := p) hu hv ht
  have bound (r : ℕ) (hr : 0 < r) (hr' : r ≤ 3^(l+1)) :
      log r ≤ 2*((l:ℝ)+1) := by
    have hu := log_le_log (by positivity : (0:ℝ) < r)
      (by exact_mod_cast hr' : (r:ℝ) ≤ 3^(l+1))
    rw [log_pow, Nat.cast_succ] at hu
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have hlog := log_separation hu hv (by linarith [Nat.cast_nonneg (α := ℝ) l])
    (bound _ hu hu') (bound _ hv hv') hw hq hne
  have hd : 0 < |(4:ℝ)^p / 3^q * (u/v) - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have he' := log_le_log (mul_pos hd (by positivity)) he
  rw [log_mul hd.ne' (by positivity), log_pow, Nat.cast_sub hn] at he'
  have h₃ : 1/2 ≤ log 3 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3⁻¹)
    rw [log_inv] at hh
    linarith
  have hf : 1 + log (q:ℝ) ≤ 1 + log (2*s) := by
    exact add_le_add le_rfl (log_le_log (by positivity)
      (by exact_mod_cast hq₀))
  have hh := mul_le_mul_of_nonneg_left hf
    (mul_nonneg logFactor_pos.le (show 0 ≤ (l:ℝ)+1 by positivity))
  unfold gapFactor
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr (Nat.cast_le.mpr hn) : (0:ℝ) ≤ n-l),
    Nat.cast_nonneg (α := ℝ) l]

/-- A quiet block cannot end later than a logarithmic multiple of its start. -/
theorem aligned_gap {s l n a : ℕ} (hl : 3 ≤ l) (hn : l ≤ n) (hs : n ≤ s)
    (ha : a ∈ nodes n) (h : Aligned s l n a) :
    (n:ℝ)+1 ≤ gapFactor s * (l+1) := by
  obtain ⟨u,v,hu,hv,hu',hv',he⟩ := aligned_ratio hl hn ha h
  have hq : 0 < s+l := by omega
  have hw : width (s+l) ≤ s+l := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
    exact (width_le _).trans (Nat.pow_le_pow_left (by decide) _)
  have ht : u < 3^(s+l) := hu'.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact approximation_gap hn hw hq (by omega) hu hv
    (hu'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ l))) hv' ht he

/-!
## Counting short records on a separated block

The initial nearest integer and the corrections recover each input
to within one grid cell. A pair of records then determines the start
when the quaternary grid is sufficiently fine.
-/

private def record (b m : ℕ) (x : ℝ) := (round x, code b m x)
private def records (m : ℕ) := Icc (0:ℤ) 1 ×ˢ alphabet m

private theorem record_mem {b m : ℕ} (hb : b ≤ 4) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    record b m x ∈ records m := by
  have hr := abs_le.mp (abs_sub_round x)
  have ht : -(1:ℝ) < round x ∧ (round x:ℝ) < 2 := by constructor <;> linarith
  have hi : -(1:ℤ) < round x ∧ round x < 2 := by exact_mod_cast ht
  exact mem_product.mpr ⟨mem_Icc.mpr (by simp only [record]; omega),
    Fintype.mem_piFinset.mpr fun _ => correction_mem hb _⟩

private theorem record_gap {b m : ℕ} {x y : ℝ} (h : record b m x = record b m y) :
    |x-y| * (b:ℝ)^m ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  simpa only [h₁, sub_sub_sub_cancel_right] using code_separates h₂

private theorem record_sum (z : ℝ) (m : ℕ) :
    ∑ p ∈ records m, codeMass z p.2 = 2 * (1+4*z)^m := by
  rw [records, sum_product]
  simp [codeMass_sum, Int.card_Icc]

theorem code_value (z : ℝ) (b m : ℕ) (x : ℝ) :
    codeMass z (code b m x) = z ^ changes b m x := by
  rw [changes, sum_range, ← Finset.prod_pow_eq_pow_sum]
  unfold codeMass
  apply prod_congr rfl
  intro i _
  unfold symbolMass code
  split <;> simp_all

private theorem ratio_close {x y r t Q : ℝ} (hx : 1/3 ≤ x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 0 ≤ Q)
    (h₃ : |x-y| * Q ≤ 1) (h₄ : |r*x-t*y| * Q ≤ 1) : |r-t| * Q ≤ 6 := by
  have hu := mul_le_mul_of_nonneg_right (abs_sub_le (r*x) (t*y) (t*x)) hq
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x),
    abs_of_nonneg ht, abs_sub_comm y x] at hu
  linarith [mul_le_mul_of_nonneg_left hx (mul_nonneg (abs_nonneg (r-t)) hq),
    mul_le_mul_of_nonneg_right ht' (mul_nonneg (abs_nonneg (x-y)) hq)]

theorem realizes (s m : ℕ) :
    ∃ x ∈ Set.Icc (1/3:ℝ) 1, activity s m x = defect s m := by
  exact Nat.sInf_mem (Set.Nonempty.image _ (Set.nonempty_Icc.mpr (by norm_num)))

theorem separated_records {m : ℕ} (I : Finset ℕ) (g : ℕ → ℕ)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 6 < |ratio (g i) - ratio (g j)| * 4^width m)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∑ i ∈ I, z ^ defect (g i) m ≤ 4 * (1+4*z)^(m+width m) := by
  choose x hx he using fun i => realizes (g i) m
  let f (i : ℕ) := (record 3 m (x i), record 4 (width m) (ratio (g i)*x i))
  have hinj : Set.InjOn f ↑I := by
    intro i hi j hj h
    by_contra hij
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h
    have ht := ratio_bounds (g j)
    have hu := record_gap h₃
    have hv := record_gap h₄
    push_cast at hu hv
    have hr := ratio_close (hx i).1 (by linarith : 0 ≤ ratio (g j)) ht.2 (by positivity)
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast width_le m : (4:ℝ)^width m ≤ 3^m)
        (abs_nonneg _)).trans hu) hv
    exact (hs i hi j hj hij).not_ge hr
  have hsum :
      ∑ p ∈ records m ×ˢ records (width m), codeMass z p.1.2 * codeMass z p.2.2 =
      4 * (1+4*z)^(m+width m) := by
    rw [sum_product]
    simp_rw [← mul_sum, record_sum, ← sum_mul, record_sum, pow_add]
    ring
  rw [← hsum]
  apply sum_le_sum_of_injOn f hinj
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have ht := ratio_bounds (g i)
    have h0 : 0 ≤ x i := by linarith [(hx i).1]
    exact mem_product.mpr ⟨record_mem (by decide) h0 (hx i).2,
      record_mem le_rfl (mul_nonneg (by linarith) h0)
        ((mul_le_of_le_one_left h0 ht.2).trans (hx i).2)⟩
  · intro i _
    simp only [f, record, code_value, ← pow_add, ← he i, activity]
    exact pow_le_pow_of_le_one hz hz' (Nat.add_le_add_left (changes_mono _ _ (span_ge ..)) _)
  · exact fun _ _ _ => mul_nonneg (codeMass_nonneg hz _) (codeMass_nonneg hz _)

theorem defect_mono (s : ℕ) : Monotone (defect s) := by
  intro m n h
  obtain ⟨x,hx,he⟩ := realizes s n
  have hl : defect s m ≤ activity s m x := Nat.sInf_le ⟨x,hx,rfl⟩
  exact hl.trans ((activity_mono s x h).trans_eq he)

/-! ## A lower bound on the number of changes -/

theorem node_at {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (1/3:ℝ) 1) :
    ∃ a ∈ nodes n, (a:ℝ) ≤ x*3^n ∧ x*3^n ≤ a+1 := by
  have hl : (↑(3^(n-1) : ℕ):ℝ) ≤ x*3^n := by
    push_cast
    have h := mul_le_mul_of_nonneg_right hx.1 (by positivity : 0 ≤ (3:ℝ)^n)
    linarith [show (3:ℝ)^(n-1)*3 = 3^n by rw [← pow_succ, Nat.sub_add_cancel hn]]
  have hu : x*3^n ≤ ↑(3^n:ℕ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) hx.2
  let a := min ⌊x*3^n⌋₊ (3^n-1)
  have h : 3^(n-1) < 3^n := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨a, mem_Ico.mpr ⟨le_min (Nat.le_floor hl) (by omega), lt_of_le_of_lt (min_le_right ..)
      (Nat.sub_lt (by positivity) one_pos)⟩,
    (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le ((Nat.cast_nonneg _).trans hl)), ?_⟩
  unfold a
  rw [Nat.cast_min, ← min_add_add_right]
  refine le_min (Nat.lt_floor_add_one _).le (hu.trans ?_)
  exact_mod_cast (Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)) (n := n))).symm.le

/-- Iterate a bound on the constant stretches of a nondecreasing count. -/
theorem length_of_gaps {f : ℕ → ℕ} (hf : Monotone f) {F : ℝ} (hF : 1 ≤ F)
    {N : ℕ} (gap : ∀ {l n : ℕ}, 3 ≤ l → l ≤ n → n ≤ N → f n = f l →
      (n:ℝ)+1 ≤ F * (l+1)) (n : ℕ) (hn : n ≤ N) :
    (n:ℝ)+2 ≤ 4 * (F + 1)^(f n + 1) := by
  have hg : 1 ≤ F + 1 := by linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 3
    · have hn' : (n:ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
      linarith [one_le_pow₀ hg (n := f n + 1)]
    have hfind : ∃ b, f b = f n := ⟨n,rfl⟩
    let b := Nat.find hfind
    let l := max 3 b
    have hb : b ≤ n := Nat.find_min' hfind rfl
    have hl : 3 ≤ l := le_max_left ..
    have hln : l ≤ n := max_le (by omega) hb
    have he : f n = f l := by
      have hm : f b = f n := Nat.find_spec hfind
      exact le_antisymm (hm.ge.trans (hf (le_max_right ..))) (hf hln)
    have hu := gap hl hln hn he
    have hh : (l:ℝ)+1 ≤ 4 * (F + 1)^(f n) := by
      by_cases h₃ : b ≤ 3
      · rw [show l = 3 from max_eq_left h₃]
        push_cast
        linarith [one_le_pow₀ hg (n := f n)]
      · have hlb : l = b := max_eq_right (by omega)
        have ht : f (l-1) < f n :=
          lt_of_le_of_ne (hf (by omega)) (Nat.find_min hfind
            (show l-1 < b by omega))
        refine le_trans ?_ ((ih (l-1) (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg ht) (by norm_num)))
        rw [Nat.cast_sub (by omega : 1 ≤ l)]
        push_cast
        linarith
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by linarith))
    linarith [Nat.cast_nonneg (α := ℝ) l]

theorem defect_length {s n : ℕ} (hs : 0 < s) (hn : n ≤ s) :
    (n:ℝ)+2 ≤ 4 * (gapFactor s + 1)^(defect s n + 1) := by
  obtain ⟨x,hx,he⟩ := realizes s n
  rw [← he]
  refine length_of_gaps (activity_mono s x) (gapFactor_ge hs) ?_ n hn
  intro l m hl hm hms he
  obtain ⟨a,ha,h₁,h₂⟩ := node_at (by omega : 1 ≤ m) hx
  exact aligned_gap hl hm hms ha (aligned_of_quiet hm h₁ h₂ he)

def horizon (s : ℕ) := depth (s/2+1)
def minimumChanges (s : ℕ) := defect s (horizon s).sqrt

theorem horizon_log {s : ℕ} (hs : 0 < s) :
    1 + log (2*s) ≤ 100 * (1 + log ((horizon s).sqrt + 2 : ℝ)) := by
  let j := Nat.log 3 (s/2+1)
  let k := (horizon s).sqrt
  have ht : (2:ℝ)*s ≤ 4 * 3^(j+1) := by
    have h : s/2+1 < 3^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact_mod_cast (by omega : 2*s ≤ 4 * 3^(j+1))
  have hu := log_le_log (by positivity) ht
  rw [log_mul (x := 4) (by norm_num) (by positivity), log_pow, Nat.cast_succ] at hu
  have hw : (10/9:ℝ)^j ≤ ((k:ℝ)+2)^2 := by
    have hf : (10/9:ℝ)^j < (horizon s:ℝ)+1 := Nat.lt_floor_add_one _
    have hk : (horizon s:ℝ)+1 ≤ ((k:ℝ)+1) * (k+1) := by
      exact_mod_cast Nat.lt_succ_sqrt (horizon s)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have he := log_le_log (by positivity) hw
  rw [log_pow, log_pow] at he
  have hl : 1/10 ≤ log (10/9) := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 10/9)
    linarith
  push_cast at he
  change _ ≤ 100 * (1 + log ((k:ℝ)+2))
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3))
      (show 0 ≤ (j:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j), Nat.cast_nonneg (α := ℝ) j]

/-- A start with r changes satisfies log(2s) = O((r+1) log(r+2)). -/
theorem start_cutoff :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 0 < s → ∀ r : ℕ, minimumChanges s ≤ r →
      1 + log (2*s) ≤ C * (r+1) * (1 + log (r+1)) := by
  let A := 9 + 4*logFactor
  have ha : 1 ≤ A := by unfold A; linarith [logFactor_pos]
  have ha' : 0 < A := by linarith
  refine ⟨200*(5+log A+log 200), ?_, ?_⟩
  · linarith [log_nonneg ha, log_nonneg (by norm_num : (1:ℝ) ≤ 200)]
  intro s hs r hr
  let t := 1 + log (2*s)
  let R := (r:ℝ)+1
  have ht : 1 ≤ t := le_add_of_nonneg_right (log_nonneg (by
    linarith [show (1:ℝ) ≤ s by exact_mod_cast hs]))
  have ht' : 0 < t := by linarith
  have hR : 1 ≤ R := by unfold R; simp
  have hR' : 0 < R := by linarith
  have hn : (horizon s).sqrt ≤ s :=
    (Nat.sqrt_le_self _).trans ((depth_le (by omega : 0 < s/2+1)).trans (by omega))
  have hb : ((horizon s).sqrt:ℝ)+2 ≤ 4*(A*t)^(r+1) := by
    refine (defect_length hs hn).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hg : gapFactor s + 1 ≤ A*t := by
      change 8 + 4*logFactor*t + 1 ≤ (9+4*logFactor)*t
      linarith
    exact (pow_le_pow_right₀ (by linarith [gapFactor_ge hs] : 1 ≤ gapFactor s + 1)
      (Nat.succ_le_succ hr)).trans (pow_le_pow_left₀ (by linarith [gapFactor_ge hs]) hg _)
  have hlog := log_le_log (by positivity) hb
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_succ,
    log_mul ha'.ne' ht'.ne'] at hlog
  have hh := log_le_sub_one_of_pos (show 0 < t/(200*R) by positivity)
  rw [log_div ht'.ne' (by positivity), log_mul (by norm_num) hR'.ne',
    le_sub_iff_add_le, le_div_iff₀ (by positivity)] at hh
  have h' : t ≤ 100 * (1 + (log 4 + R*(log A+log t))) :=
    (horizon_log hs).trans (by unfold R t at *; linarith)
  change t ≤ 200*(5+log A+log 200)*R*(1+log R)
  have h₁ := log_nonneg ha
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 200)
  have h₃ := log_nonneg hR
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    show 0 ≤ R*(4+log A+log 200)*log R by positivity]

theorem minimumChanges_tendsto : Filter.Tendsto minimumChanges Filter.atTop Filter.atTop := by
  open Filter in
    obtain ⟨A,_,h⟩ := start_cutoff
    apply tendsto_atTop.mpr
    intro r
    have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop 0, ht.eventually
      (eventually_ge_atTop (A * (r+1) * (1 + log (r+1))))] with s hs hu
    by_contra! he
    change A * (r+1) * (1 + log (r+1)) ≤ log s at hu
    linarith [h s hs r he.le, log_le_log (by positivity : (0:ℝ) < s)
      (by linarith [Nat.cast_nonneg (α := ℝ) s] : (s:ℝ) ≤ 2*s)]

/-! ## A logarithmic number of digits separates any two starts -/

theorem width_sub {i j : ℕ} (h : i ≤ j) : width j - width i ≤ j-i := by
  have hb : 3^j < 4^(j-i + width i + 1) := by
    rw [Nat.add_assoc, pow_add]
    have he : 3^j = 3^(j-i)*3^i := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [he]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide) _)
      (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
  have : width j < j-i+width i+1 :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 4) (by positivity : 3^j ≠ 0)).mpr hb
  omega

theorem ratio_quotient {i j : ℕ} (h : i < j) :
    (4:ℝ)^(width j - width i) / 3^(j-i) = ratio j / ratio i := by
  have hw : width i ≤ width j :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h.le)
  rw [ratio, ratio, pow_sub₀ _ (by norm_num) hw, pow_sub₀ _ (by norm_num) h.le]
  field_simp

theorem separate_ratio {i j m : ℕ} (h : i < j)
    (hm : 200 + 2*logFactor*(1+log (j:ℝ)) ≤ m) :
    6 < |ratio i - ratio j| * 4^width m := by
  let p := width j - width i
  let q := j-i
  have hq : 0 < q := Nat.sub_pos_of_lt h
  have hne := power_ratio_ne (p := p) (a := 1) (b := 1) one_pos one_pos
    (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hq.ne')
  have hg := log_separation one_pos one_pos le_rfl (by simp) (by simp)
    (width_sub h.le) hq hne
  have he : (4:ℝ)^p / 3^q = ratio j / ratio i := ratio_quotient h
  change -(logFactor * (1+log q) * 1) <
    log |(4:ℝ)^p / 3^q * ((1:ℕ)/(1:ℕ):ℝ) - 1| at hg
  simp only [Nat.cast_one, div_one, mul_one, he] at hg hne
  by_contra! hu
  have hi := (ratio_bounds i).1
  have hp : 0 < ratio i := by linarith
  have hd : |ratio j / ratio i - 1| * 3^m ≤ 96 := by
    rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_mul_eq_mul_div,
      div_le_iff₀ hp, abs_sub_comm]
    have hw := (lt_div_iff₀ (by positivity : (0:ℝ) < 3^m)).mp (ratio_bounds m).1
    linarith [mul_le_mul_of_nonneg_left hw.le (abs_nonneg (ratio i - ratio j))]
  have hl := log_le_log (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)) hd
  rw [log_mul (abs_pos.mpr (sub_ne_zero.mpr hne)).ne' (by positivity), log_pow] at hl
  have h₃ : 1/2 ≤ log 3 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3)]
  have hqj := log_le_log (by positivity : (0:ℝ) < q) (Nat.cast_le.mpr (Nat.sub_le j i))
  linarith [mul_le_mul_of_nonneg_left hqj logFactor_pos.le,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) m),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 96)]

end Erdos125
