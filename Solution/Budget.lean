module

public import Solution.Windows

/-! # Counting restart lists -/

@[expose] public section
noncomputable section
namespace Erdos125.Scan
open Finset Real Filter

/-! ## Distances between inexpensive gaps in a backward scan -/

section
open scoped Classical

def cutoff (j : ℕ) := exp (((2:ℝ)^j)^2)

theorem cutoff_mono : Monotone cutoff := fun _ _ h => exp_le_exp.mpr
  (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h) _)

theorem exists_level (n : ℕ) : ∃ j, (n:ℝ) < cutoff j := by
  refine ⟨n,lt_of_lt_of_le ?_ (add_one_le_exp _)⟩
  have h : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
  nlinarith

def level (n : ℕ) := Nat.find (exists_level n)

theorem below (n : ℕ) : (n:ℝ) < cutoff (level n) := Nat.find_spec (exists_level n)

theorem reached {n j : ℕ} : j < level n ↔ cutoff j ≤ n := by
  constructor
  · intro h
    exact le_of_not_gt (Nat.find_min (exists_level n) h)
  intro h
  exact lt_of_not_ge fun he => (below n).not_ge ((cutoff_mono he).trans h)

theorem level_mono : Monotone level := by
  intro m n h
  exact Nat.find_min' (exists_level m) ((Nat.cast_le.mpr h).trans_lt (below n))

theorem level_le (n : ℕ) : (level n:ℝ) ≤ 1 + log (1+log (n+1:ℝ)) := by
  have hn := log_nonneg (show 1 ≤ (n:ℝ)+1 by simp)
  cases he : level n with
  | zero => simpa using add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right hn))
  | succ j =>
    have h := reached.mp (show j < level n by omega)
    have h₁ := log_le_log (exp_pos _) (h.trans (le_add_of_nonneg_right zero_le_one))
    rw [log_exp] at h₁
    have h₂ := log_le_log (by positivity) (h₁.trans (le_add_of_nonneg_left zero_le_one))
    rw [log_pow,log_pow] at h₂
    push_cast at *
    nlinarith [log_two_gt_d9]

theorem band_le {n : ℕ} (hn : 3 ≤ n) :
    ((Nat.log 2 n:ℝ)+1)^2 ≤ exp (8*(level n:ℝ)) := by
  have hl : 1 ≤ level n := by
    apply reached.mpr
    simp only [cutoff,pow_zero,one_pow]
    linarith [exp_one_lt_d9,show (3:ℝ) ≤ n by exact_mod_cast hn]
  have h : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hh := log_le_log (by positivity) (h.trans (below n).le)
  rw [cutoff,log_exp,log_pow] at hh
  have hu := one_le_pow₀ (n := level n) (by norm_num : (1:ℝ) ≤ 2)
  have h₁ : (Nat.log 2 n:ℝ)+1 ≤ 3*((2:ℝ)^level n)^2 := by
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow,log_mul (by norm_num)
    (by positivity),log_pow,log_pow]
  push_cast
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),log_two_lt_d9,
    show (1:ℝ) ≤ level n by exact_mod_cast hl]

private theorem distant {d n s : ℕ} {z : ℝ} (hz : 10000 + 100*logFactor ≤ z)
    (hd : 0 < d) (hn : n ≤ d) (hl : exp (z^2) ≤ n)
    (hp : (defect s n:ℝ) < z) (hq : (defect (s+d) n:ℝ) < z) :
    exp (z^6) ≤ d := by
  by_contra! h
  have he : 10000 ≤ z := by linarith [logFactor_pos]
  have hz₀ : 0 < z := by linarith
  have hd₀ : (0:ℝ) < d := by positivity
  have hg : 2*gapFactor d + 1 ≤ z^8 := by
    have h₁ := log_le_log hd₀ h.le
    rw [log_exp] at h₁
    have h₂ : 1 + log (2*d) ≤ 2*z^6 := by
      rw [log_mul (by norm_num) hd₀.ne']
      linarith [log_two_lt_d9,le_self_pow₀ (by linarith : 1 ≤ z) (by decide : 6 ≠ 0)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ logFactor_pos.le
    have h₄ := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ z^6)
    have h₅ := pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 7 ≤ 8)
    unfold gapFactor
    linarith [mul_pos logFactor_pos (pow_pos hz₀ 6),le_self_pow₀ (by linarith : 1 ≤ z) (by decide : 6 ≠ 0)]
  have h₁ := pair_length s hd hn
  have h₂ := log_le_log (exp_pos _) (hl.trans
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans h₁))
  rw [log_exp,log_mul (by norm_num) (by have := gapFactor_ge hd; positivity),log_pow] at h₂
  have h₃ := log_le_log (by linarith [gapFactor_ge hd]) hg
  rw [log_pow] at h₃
  have h₄ := log_le_rpow_div hz₀.le (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at h₄
  have h₅ : 100 ≤ √z := (Real.le_sqrt (by norm_num) hz₀.le).mpr (by linarith)
  have h₆ : log (2*gapFactor d+1) ≤ z/5 := by
    push_cast at h₃
    nlinarith [Real.sq_sqrt hz₀.le]
  have h₇ := mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg (α := ℝ)
    (defect s n + defect (s+d) n + 1))
  push_cast at h₂ h₇
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem separated {i t u d e j : ℕ} (hj : 10000 + 100*logFactor ≤ (2:ℝ)^j)
    (hu : u+e ≤ t) (hd : j < level d) (he : j < level e)
    (hp : (defect (i+t) d:ℝ) < 2^j) (hq : (defect (i+u) e:ℝ) < 2^j) :
    (2:ℝ)^j * cutoff (2*j+1) ≤ (t:ℝ)-u := by
  let z := (2:ℝ)^j
  have h₁ : 10000 ≤ z := by linarith [logFactor_pos]
  have h₂ : 0 < z := by positivity
  have hm : exp (z^2) ≤ (min d e:ℕ) := by
    rw [Nat.cast_min]
    exact le_min (reached.mp hd) (reached.mp he)
  have he' : 0 < e := Nat.cast_pos.mp ((exp_pos _).trans_le (reached.mp he))
  have h₃ : z * cutoff (2*j+1) ≤ exp (z^6) := by
    rw [cutoff,pow_succ _ (2*j),Nat.mul_comm 2,pow_mul]
    change z * exp ((z^2*2)^2) ≤ _
    apply le_trans (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp z)) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith [le_self_pow₀ (by linarith : 1 ≤ z) (by decide : 4 ≠ 0),
      mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ z^4),
      pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : 5 ≤ 6)]
  rw [← Nat.cast_sub (by omega : u ≤ t)]
  refine h₃.trans (distant (s := i+u) hj (by omega) (by omega) hm
    ((Nat.cast_le.mpr (defect_mono _ (min_le_right d e))).trans_lt hq) ?_)
  rw [show i+u+(t-u) = i+t by omega]
  exact (Nat.cast_le.mpr (defect_mono _ (min_le_left d e))).trans_lt hp

end

/-! ## Counting the large gaps in a chain

At each level the excess in the count is at most one. Before the
next inexpensive gap it is bounded by the unspent distance to that
gap, normalized by the separation bound.
-/

section
open scoped Classical

def Fits (H : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | n, t::l => t+H < n ∧ Fits H t l

def tally (f : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | n, t::l => f t (n-t) + tally f t l

def fee (s : ℕ) := tally (fun t d => (defect (s+t) d:ℝ))
def units := tally (fun _ d => (level d:ℝ))
def flag (j d : ℕ) : ℝ := if j < level d then 1 else 0
def hits (j : ℕ) := tally fun _ d => flag j d

variable {s n H j : ℕ} {l : List ℕ}

theorem fee_nonneg (s n : ℕ) (l : List ℕ) : 0 ≤ fee s n l := by
  unfold fee
  induction l generalizing n with
  | nil => exact le_rfl
  | cons t l ih => rw [tally]; exact add_nonneg (Nat.cast_nonneg _) (ih t)

theorem units_length (h : Fits H n l) : level H * (l.length:ℝ) ≤ units n l := by
  induction l generalizing n with
  | nil => simp [units,tally]
  | cons t l ih =>
    rw [Fits] at h
    have hs : (level H:ℝ) ≤ level (n-t) := Nat.cast_le.mpr (level_mono (by omega))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    change _ ≤ (level (n-t):ℝ) + units t l
    linarith [ih h.2]

private def balance (s n j : ℕ) (l : List ℕ) :=
  hits j n l - hits (2*j+1) n l - (fee s n l + l.length)/(2:ℝ)^j

private theorem chain (h : Fits H n l) (hj : 10000+100*logFactor ≤ (2:ℝ)^j) :
    balance s n j l ≤ 1 ∧
    ∀ u e, n ≤ u → j < level e → (defect (s+u) e:ℝ) < 2^j →
      balance s n j l * (2^j * cutoff (2*j+1)) ≤ (u:ℝ)-n := by
  induction l generalizing n with
  | nil =>
    simp only [balance,hits,fee,tally,List.length_nil,Nat.cast_zero,add_zero,sub_zero,
      zero_div,zero_mul]
    exact ⟨zero_le_one,fun _ _ hu _ _ => sub_nonneg.mpr (Nat.cast_le.mpr hu)⟩
  | cons t l ih =>
    rw [Fits] at h
    let z := (2:ℝ)^j
    let D := z * cutoff (2*j+1)
    let d := n-t
    let r := (defect (s+t) d:ℝ)
    have hz : 0 < z := by positivity
    have hD : 0 < D := mul_pos hz (exp_pos _)
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have h₁ := ih h.2
    have hn : (n:ℝ) = t + (d:ℝ) := by exact_mod_cast (show n = t+d by unfold d; omega)
    have hb : balance s n j (t::l) =
        balance s t j l + (flag j d - r/z) - flag (2*j+1) d - 1/z := by
      simp only [balance,hits,fee,tally,List.length_cons,Nat.cast_succ,r,d,z]
      ring
    have he : balance s t j l + (flag j d - r/z) ≤ 1 ∧
        ∀ u e, n ≤ u → j < level e → (defect (s+u) e:ℝ) < 2^j →
          (balance s t j l + (flag j d - r/z))*D ≤ (u:ℝ)-t := by
      by_cases hc : j < level d ∧ r < z
      · have ht := h₁.2 t d le_rfl hc.1 hc.2
        rw [sub_self] at ht
        have ht' := nonpos_of_mul_nonpos_left ht hD
        have hu : balance s t j l + (flag j d - r/z) ≤ 1 := by
          rw [flag,ite_eq_left hc.1]
          linarith [div_nonneg hr hz.le]
        refine ⟨hu,fun u e hu' he he' => ?_⟩
        exact (mul_le_of_le_one_left hD.le hu).trans
          (separated hj (by unfold d; omega : t+d ≤ u) he hc.1 he' hc.2)
      have hh : flag j d ≤ r/z := by
        rw [flag]
        split
        next h => exact (one_le_div hz).mpr (le_of_not_gt fun a => hc ⟨h,a⟩)
        exact div_nonneg hr hz.le
      refine ⟨by linarith [h₁.1],fun u e hu he he' => ?_⟩
      exact (mul_le_mul_of_nonneg_right (by linarith : balance s t j l + (flag j d-r/z)
        ≤ balance s t j l) hD.le).trans (h₁.2 u e (by omega) he he')
    rw [hb]
    have hp : 0 ≤ 1/z := by positivity
    by_cases ht : 2*j+1 < level d
    · rw [show flag (2*j+1) d = 1 from ite_eq_left ht]
      refine ⟨by linarith [he.1],fun u e hu _ _ => ?_⟩
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [he.1]) hD.le).trans
        (sub_nonneg.mpr (Nat.cast_le.mpr hu))
    have hf : flag (2*j+1) d = 0 := ite_eq_right ht
    rw [hf,sub_zero]
    refine ⟨by linarith [he.1],fun u e hu h₃ h₄ => ?_⟩
    have hh : (d:ℝ) ≤ 1/z*D := by
      rw [show 1/z*D = cutoff (2*j+1) by unfold D; field_simp]
      exact (lt_of_not_ge (mt reached.mpr ht)).le
    change _ * D ≤ _
    rw [sub_mul]
    linarith only [hn,hh,he.2 u e hu h₃ h₄]


private theorem sum_flag {d L J : ℕ} (hd : level d ≤ L) :
    (level d:ℝ) ≤ J + ∑ i ∈ range L, flag (J+i) d := by
  have he : (range L).filter (fun i => J+i < level d) = range (level d-J) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [flag,← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (show level d ≤ J+(level d-J) by omega)

private theorem high_flag (d L J : ℕ) :
    2 * (∑ i ∈ range L, flag (2*(J+i)+1) d) ≤ (level d:ℝ) := by
  have he : (range L).filter (fun i => 2*(J+i)+1 < level d) ⊆ range (level d/2) := by
    intro i hi
    simp only [mem_filter,mem_range] at *
    omega
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ho := card_le_card he
  rw [card_range] at ho
  exact_mod_cast (show 2*((range L).filter (fun i => 2*(J+i)+1 < level d)).card ≤ level d by omega)

private theorem levels {J L : ℕ} (h : Fits H n l) (hl : level n ≤ L) :
    units n l ≤ J * (l.length:ℝ) + ∑ i ∈ range L, hits (J+i) n l ∧
      2 * (∑ i ∈ range L, hits (2*(J+i)+1) n l) ≤ units n l := by
  induction l generalizing n with
  | nil => simp [units,hits,tally]
  | cons t l ih =>
    rw [Fits] at h
    specialize ih h.2 ((level_mono (by omega : t ≤ n)).trans hl)
    change (level (n-t):ℝ) + units t l ≤ (J:ℝ) * (↑(t::l).length:ℝ) +
      ∑ i ∈ range L, (flag (J+i) (n-t) + hits (J+i) t l) ∧
      2 * (∑ i ∈ range L, (flag (2*(J+i)+1) (n-t) + hits (2*(J+i)+1) t l)) ≤
        (level (n-t):ℝ) + units t l
    rw [sum_add_distrib,sum_add_distrib,List.length_cons,Nat.cast_succ]
    constructor
    · linarith [sum_flag (J := J) ((level_mono (Nat.sub_le n t)).trans hl),ih.1]
    linarith [high_flag (n-t) L J,ih.2]

private theorem geometric_bound (J L : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ i ∈ range L, x / (2:ℝ)^(J+i) ≤ 2*x/2^J := by
  have he := geom_sum_mul_neg (1/2:ℝ) L
  have hu : (∑ i ∈ range L, (1/2:ℝ)^i) ≤ 2 := by
    linarith [show 0 ≤ (1/2:ℝ)^L by positivity]
  calc
    _ = (x/2^J)*(∑ i ∈ range L, (1/2:ℝ)^i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_add,div_pow,one_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

theorem chain_bound {J : ℕ} (hj : 10000+100*logFactor ≤ (2:ℝ)^J) (hJ : 4*J+64 ≤ level H)
    (h : Fits H n l) (s : ℕ) :
    units n l ≤ 16*fee s n l / 2^J + 8*level n := by
  let L := level n
  have hb (i : ℕ) (_ : i ∈ range L) :
      hits (J+i) n l ≤ hits (2*(J+i)+1) n l + (fee s n l + l.length)/2^(J+i) + 1 := by
    have ht := (chain (s := s) h (hj.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right J i)))).1
    unfold balance at ht
    linarith only [ht]
  have ht := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at ht
  have hu := geometric_bound J L (fee s n l + l.length)
    (add_nonneg (fee_nonneg ..) (Nat.cast_nonneg _))
  have hv : (4*J+64:ℝ) * l.length ≤ units n l :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ : 4*(J:ℝ)+64 ≤ level H)
      (by positivity)).trans (units_length h)
  have hw : (l.length:ℝ)/2^J ≤ l.length :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hr := levels (J := J) (L := L) h le_rfl
  unfold L at *
  rw [mul_div_assoc,add_div] at hu
  rw [mul_div_assoc]
  linarith only [ht,hu,hv,hw,hr.1,hr.2,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) l.length),
    Nat.cast_nonneg (α := ℝ) l.length, Nat.cast_nonneg (α := ℝ) (level n)]

end

/-! ## Summing the weights of restart lists -/
open scoped Classical

variable {H n : ℕ} {δ B : ℝ}

private def kernel (δ B : ℝ) (s n t : ℕ) :=
  exp (-(δ*defect (s+t) (n-t)) - B*level (n-t))

private theorem kernel_bound (wc : WindowCount) (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ H ≥ 3, ∀ s n, ∑ t ∈ range (n-H), kernel δ B s n t ≤ 1/2 := by
  obtain ⟨A,hA,h⟩ := wc.endpoints hd
  refine ⟨8+2*A,by positivity,fun H hH s n => ?_⟩
  let f (u : ℕ) := exp (-(δ*defect u (s+n-u))) / ((Nat.log 2 (s+n-u):ℝ)+1)^2
  have hu : ∑ t ∈ range (n-H), f (s+t) ≤ A := by
    have hi : Function.Injective (s+·) := fun _ _ => Nat.add_left_cancel
    rw [← sum_image (f := f) hi.injOn]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (h (s+n))
    · rintro _ hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      simp only [mem_range] at *
      omega
    intro u _ _
    unfold f
    positivity
  have hv : 2*A ≤ exp (2*A) := by linarith [add_one_le_exp (2*A)]
  apply le_of_mul_le_mul_left _ (exp_pos (2*A))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (hu.trans (by linarith))
  intro t ht
  have hn : 3 ≤ n-t := by simp only [mem_range] at ht; omega
  have hl : 1 ≤ level (n-t) := by
    apply reached.mpr
    simp only [cutoff,pow_zero,one_pow]
    linarith [exp_one_lt_d9,show (3:ℝ) ≤ ↑(n-t:ℕ) by exact_mod_cast hn]
  rw [kernel,← exp_add]
  change _ ≤ f (s+t)
  unfold f
  rw [Nat.add_sub_add_left,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (band_le hn) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith [show (1:ℝ) ≤ level (n-t) by exact_mod_cast hl]

private def weight (δ B : ℝ) (s n : ℕ) (l : List ℕ) :=
  exp (-(δ*fee s n l) - B*units n l)

private theorem mass (h : ∀ s n, ∑ t ∈ range (n-H), kernel δ B s n t ≤ 1/2)
    (s n : ℕ) (S : Finset (List ℕ)) (hs : ∀ l ∈ S, Fits H n l) :
    ∑ l ∈ S, weight δ B s n l ≤ 2 := by
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    let f : List ℕ → ℕ := fun l => l.headD 0
    have hv : ∀ l ∈ S.erase [], f l ∈ range (n-H) := by
      rintro (_|⟨t,l⟩) hl
      · simp at hl
      have he := hs _ (mem_of_mem_erase hl)
      rw [Fits] at he
      change t ∈ range _
      rw [mem_range]
      omega
    have hle : ∑ l ∈ S.erase [], weight δ B s n l ≤ 1 := by
      rw [← sum_fiberwise_of_maps_to hv]
      refine (sum_le_sum (g := fun t => kernel δ B s n t * 2) ?_).trans ?_
      · intro t ht
        let U := (S.erase []).filter (fun l => f l = t)
        have he (l) (hl : l ∈ U) : l = t :: l.tail ∧ Fits H t l.tail := by
          obtain ⟨hl,he⟩ := mem_filter.mp hl
          obtain ⟨hn,hl⟩ := mem_erase.mp hl
          cases l with
          | nil => contradiction
          | cons a l =>
            change a = t at he
            subst a
            exact ⟨rfl,(show _ ∧ Fits H t l from hs _ hl).2⟩
        have htail : Set.InjOn (List.tail (α := ℕ)) ↑U := by
          intro l hl k hk he'
          exact (he l hl).1.trans ((congrArg (t :: ·) he').trans (he k hk).1.symm)
        have hw := ih t (by have := mem_range.mp ht; omega) (U.image List.tail) (by
          intro l hl
          obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
          exact (he k hk).2)
        rw [sum_image htail] at hw
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (exp_pos _).le)
        rw [mul_sum]
        apply le_of_eq
        refine sum_congr rfl fun l hl => ?_
        conv_lhs => rw [(he l hl).1]
        simp only [weight,kernel,units,fee,tally,← exp_add]
        congr 1
        ring
      rw [← sum_mul]
      linarith [h s n]
    by_cases hm : [] ∈ S
    · rw [← add_sum_erase S _ hm,show weight δ B s n [] = 1 by simp [weight,fee,units,tally]]
      linarith
    rw [erase_eq_of_notMem hm] at hle
    linarith


def Budget (δ C : ℝ) (H : ℕ) :=
  1 ≤ H ∧ 1 ≤ level H ∧ ∀ s n, ∀ S : Finset (List ℕ), (∀ l ∈ S, Fits H n l) →
    ∑ l ∈ S, exp (level H * (l.length:ℝ) - δ * fee s n l) ≤ exp (C*(level n+1))

theorem budget (wc : WindowCount) (hd : 0 < δ) : ∃ H : ℕ, ∃ C : ℝ, 1 ≤ C ∧ Budget δ C H := by
  obtain ⟨B,hB,hk⟩ := kernel_bound wc (half_pos hd)
  obtain ⟨J,hj⟩ := pow_unbounded_of_one_lt (max (10000+100*logFactor) (32*(B+1)/δ))
    (by norm_num : (1:ℝ) < 2)
  have hj₁ := (le_max_left ..).trans hj.le
  have hj₂ := (div_le_iff₀ hd).mp ((le_max_right ..).trans hj.le)
  obtain ⟨H,hH⟩ := exists_nat_gt (max (3:ℝ) (cutoff (4*J+64)))
  have hl : 3 ≤ H := by exact_mod_cast ((le_max_left ..).trans hH.le : (3:ℝ) ≤ H)
  have hh := reached.mpr ((le_max_right ..).trans hH.le)
  refine ⟨H,8*(B+1),by linarith,by omega,by omega,fun s n S hs => ?_⟩
  let C := 8*(B+1)
  have he (l) (h : l ∈ S) :
      exp (level H * (l.length:ℝ) - δ * fee s n l) ≤
        exp (C*level n) * weight (δ/2) B s n l := by
    rw [weight,← exp_add,exp_le_exp]
    have ht := mul_le_mul_of_nonneg_left (chain_bound hj₁ hh.le (hs _ h) s)
      (by positivity : 0 ≤ B+1)
    have hu : (B+1)*(16*fee s n l/2^J) ≤ δ/2*fee s n l := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hj₂ (fee_nonneg s n l)]
    unfold C
    linarith only [ht,hu,units_length (hs _ h)]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  change _ ≤ exp (C * _)
  rw [mul_add,mul_one,exp_add]
  exact mul_le_mul_of_nonneg_left ((mass (hk H hl) s n S hs).trans
    (by unfold C; linarith [add_one_le_exp (8*(B+1))])) (exp_pos _).le

end Erdos125.Scan
