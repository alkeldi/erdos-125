module

public import Solution.Subdivision
public import Matveev.Statement
import Mathlib.Tactic.FinCases

/-! # Logarithmic separation and scale spacing -/

@[expose] public section
noncomputable section
namespace Erdos125
open Real

/-! ## Separation of a matched slope from a rational number -/

section
open Height

private theorem rational_height {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {H : ℝ} (hh : 1 ≤ H) (hu : log a ≤ H) (hv : log b ≤ H) :
    logHeight₁ ((a:ℚ)/b) ≤ 2*H ∧ |log ((a:ℝ)/b)| ≤ 2*H ∧ 0.16 ≤ 2*H := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have h₁ := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have h₂ := log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  rw [log_div (by positivity) (by positivity), abs_le]
  refine ⟨?_, by constructor <;> linarith, by linarith⟩
  rw [div_eq_mul_inv]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv, Rat.logHeight₁_natCast, Rat.logHeight₁_natCast]
  linarith

def logFactor := 32 * Matveev.CReal 3

theorem logFactor_pos : 0 < logFactor := by
  unfold logFactor Matveev.CReal
  positivity

theorem log_separation {a b p q : ℕ} (ha : 0 < a) (hb : 0 < b)
    {H : ℝ} (hh : 1 ≤ H) (hu : log a ≤ H) (hv : log b ≤ H)
    (hp : p ≤ q) (hq : 0 < q) (hne : (4:ℝ)^p / 3^q * (a/b) ≠ 1) :
    -(logFactor * (1 + log q) * H) < log |(4:ℝ)^p / 3^q * (a/b) - 1| := by
  let α : Fin 3 → ℚ := ![4, 3, (a:ℚ)/b]
  let z : Fin 3 → ℤ := ![p, -(q:ℤ), 1]
  let A : Fin 3 → ℝ := ![4, 4, 2*H]
  let σ := algebraMap ℚ ℝ
  have he : σ (∏ i, α i ^ z i) = (4:ℝ)^p / 3^q * (a/b) := by
    simp [Fin.prod_univ_succ, α, z, σ, zpow_neg, div_eq_mul_inv, mul_assoc]
  have hn : ∏ i, α i ^ z i ≠ 1 := by
    intro h
    exact hne (by rw [← he, h, map_one])
  have hα (i) : 0 < σ (α i) := by
    fin_cases i <;> norm_num [α, σ]
    positivity
  have hA (i) : logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i := by
    have hc (d : ℕ) [NeZero d] (hd : d ≤ 4) :
        logHeight₁ (d:ℚ) ≤ 4 ∧ |log (d:ℝ)| ≤ 4 ∧ (0.16:ℝ) ≤ 4 := by
      have hl : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
      rw [Rat.logHeight₁_natCast, abs_of_nonneg (log_nonneg hl)]
      have he' := log_le_sub_one_of_pos (show (0:ℝ) < d by positivity)
      have hd' : (d:ℝ) ≤ 4 := by exact_mod_cast hd
      constructor <;> [skip; constructor] <;> linarith
    fin_cases i
    · simpa [α, σ, A] using hc 4 le_rfl
    · simpa [α, σ, A] using hc 3 (by decide)
    · simpa [α, σ, A] using rational_height ha hb hh hu hv
  have hB (i) : |(z i:ℝ)| ≤ q := by
    fin_cases i <;> simp [z] <;> exact_mod_cast (by omega)
  have h := Matveev.matveev_real σ (by decide : 0 < 3) α hα z A hA q hB hn
  rw [he] at h
  simp only [Module.finrank_self, Nat.cast_one, one_pow, log_one, add_zero, mul_one,
    Fin.prod_univ_succ, A, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_succ, Fin.prod_univ_zero] at h
  unfold logFactor
  convert h using 1
  ring

theorem power_ratio_ne {p q a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : a < 3^q) :
    (4:ℝ)^p / 3^q * (a/b) ≠ 1 := by
  intro he
  rw [div_mul_div_comm, div_eq_iff (by positivity), one_mul] at he
  have h : 4^p * a = 3^q * b := by exact_mod_cast he
  have hc : Nat.Coprime (3^q) (4^p) := (show Nat.Coprime 3 4 by decide).pow _ _
  have hd := hc.dvd_of_dvd_mul_left (show 3^q ∣ 4^p * a from ⟨b,h⟩)
  exact hu.not_ge (Nat.le_of_dvd ha hd)

end

/-! ## A lower bound for the length of a separated block -/

private theorem error_bound {M N : ℕ} (hm : 0 < M) (hn : 0 < N)
    (he : error M ≤ 1 / (N+1)) :
    log N ≤ 12 + logFactor * (1 + log M) := by
  have h₄ : 0 < log 4 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have hangle : 0 ≤ angle ∧ angle ≤ 1 :=
    ⟨div_nonneg h₃.le h₄.le, (div_le_one h₄).mpr (log_le_log (by norm_num) (by norm_num))⟩
  have hr := abs_le.mp (abs_sub_round (M*angle))
  have hb : -(1:ℝ) < ↑(round (M*angle)) ∧ ↑(round (M*angle)) < (M:ℝ)+1 := by
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) M,hangle.1,hangle.2]
  have hb' : -(1:ℤ) < round (M*angle) ∧ round (M*angle) < (M:ℤ)+1 := by exact_mod_cast hb
  obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ round (M*angle) by omega)
  have hp' : p ≤ M := by omega
  let y := (4:ℝ)^p / 3^M
  have hy : 0 < y := by unfold y; positivity
  have hne : y ≠ 1 := by
    simpa [y] using power_ratio_ne (p := p) (a := 1) (b := 1) one_pos one_pos
      (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hm.ne')
  have hlog : -(logFactor * (1+log M)) < log |y-1| := by
    have hh : (4:ℝ)^p / 3^M * ((1:ℕ)/(1:ℕ):ℝ) ≠ 1 := by simpa using hne
    simpa [y] using log_separation one_pos one_pos (H := 1) le_rfl (by simp) (by simp) hp' hm hh
  have heq : |log y| = error M * log 4 := by
    rw [error, hp, Int.cast_natCast, ← abs_of_pos h₄, ← abs_mul, abs_eq_abs]
    right
    unfold y angle
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
    field_simp
    ring
  have hy' : y ≤ 4 := by
    rw [← log_le_log_iff hy (by norm_num : (0:ℝ) < 4)]
    exact (le_abs_self _).trans (heq.le.trans
      (mul_le_of_le_one_left h₄.le ((abs_sub_round _).trans (by norm_num))))
  have hd : |y-1| ≤ 4 * |log y| := by
    have h := one_sub_inv_le_log_of_pos hy
    have ht := mul_le_mul_of_nonneg_right h hy.le
    rw [sub_mul, inv_mul_cancel₀ hy.ne'] at ht
    have hi := mul_le_mul (le_abs_self (log y)) hy' hy.le (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [log_le_sub_one_of_pos hy, neg_le_abs (log y), abs_nonneg (log y)]
  have hu : |y-1| * N ≤ 12 := by
    rw [heq] at hd
    have he' := (le_div_iff₀ (by positivity)).mp he
    have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    have h₂ : 0 ≤ error M := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₂ (Nat.cast_nonneg (α := ℝ) N))]
  have hh := log_le_log (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)) hu
  rw [log_mul (abs_pos.mpr (sub_ne_zero.mpr hne)).ne' (by positivity)] at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]

def denominatorConstant := 12 + 3*logFactor

theorem denominator_pos : 0 < denominatorConstant := by
  unfold denominatorConstant
  linarith [logFactor_pos]

theorem find_scale {N : ℕ} (hn : 0 < N) :
    ∃ M : ℕ, 0 < M ∧ M ≤ N ∧ Spaced M ∧
      log N ≤ denominatorConstant * (Nat.log 3 M + 1 : ℝ) := by
  obtain ⟨M,hm,hN,hs,he⟩ := spaced_below hn
  refine ⟨M,hm,hN,hs,(error_bound hm hn he).trans ?_⟩
  have ht := log_le_log (by positivity : (0:ℝ) < M)
    (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 3) M).le :
      (M:ℝ) ≤ 3^(Nat.log 3 M + 1))
  rw [log_pow, Nat.cast_succ] at ht
  have h : 1 + log M ≤ 3 * (Nat.log 3 M + 1 : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 M),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  unfold denominatorConstant
  linarith [mul_le_mul_of_nonneg_left h logFactor_pos.le,
    Nat.cast_nonneg (α := ℝ) (Nat.log 3 M)]

end Erdos125
