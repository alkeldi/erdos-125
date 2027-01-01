module

public import Solution.Prefixes
public import Solution.Recovery

/-! # Information on a common set of sites -/

@[expose] public section
noncomputable section
namespace Erdos125.Scan
open Finset Real

/-! ## Recovering many sites with a small total cost on following blocks -/

section
open scoped Classical

def zone (j T : ℕ) := Ico (j-T) (j+T)

def jump (s : ℕ) := 2*(buffer s+1)

theorem jump_large (s : ℕ) : 2 ≤ jump s := by unfold jump; omega

variable {s n d : ℕ} {R ε c M : ℝ} {g h q : ℕ → ℝ} {S : Finset ℕ}

private theorem up {U V : Finset ℕ} (hh : ∀ t, 0 ≤ h t) (hv : U ⊆ V) :
    ∑ i ∈ U, h i ≤ ∑ i ∈ V, h i :=
  sum_le_sum_of_subset_of_nonneg hv fun _ _ _ => hh _

private theorem zoom {j : ℕ} (hg : ∀ t, 0 ≤ g t)
    (hm : ∑ t ∈ range n, g t ≤ M) (hc : c ≤ g j)
    (hj : j + jump s ^ d ≤ n) (he : 0 ≤ ε) (hd : M < (1+ε)^d*c) :
    ∃ T : ℕ, 0 < T ∧ jump s*T ≤ jump s^d ∧
      ∑ t ∈ zone j (jump s*T), g t ≤ (1+ε)*∑ t ∈ zone j T, g t := by
  have hp := jump_large s
  by_contra! hn
  have grow (i) (hi : i ≤ d) : (1+ε)^i*c ≤ ∑ t ∈ zone j (jump s^i), g t := by
    induction i with
    | zero =>
      simp only [pow_zero,one_mul]
      exact hc.trans (single_le_sum (f := g) (fun _ _ => hg _)
        (show j ∈ zone j 1 from mem_Ico.mpr (by omega)))
    | succ i ih =>
      rw [pow_succ',mul_assoc,pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
        (hn _ (by positivity) (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) hi)).le
  apply hd.not_ge
  refine (grow d le_rfl).trans ((up hg ?_).trans hm)
  intro i hi
  exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le hj)

private theorem greedy {T : ℕ → ℕ} (hh : ∀ t, 0 ≤ h t) (hq : ∀ t, 0 ≤ q t)
    (hg : ∀ t, g t = h t + q t) (S : Finset ℕ)
    (ht : ∀ j ∈ S, 0 < T j ∧ 2*T j+2 < s ∧ j+jump s*T j+5 ≤ n ∧ n ≤ s)
    (hs : ∀ j ∈ S, ∑ t ∈ zone j (jump s*T j), g t ≤ (1+ε)*∑ t ∈ zone j (T j), g t) :
    ∃ A B, A ⊆ S.biUnion (fun j => zone j (T j)) ∧ Recovers s A B ∧
      (∀ t ∈ B, t+5 ≤ n) ∧ (∑ t ∈ S, h t) ≤ (∑ t ∈ A, h t) + ε*(∑ t ∈ A, g t) ∧
      (∑ t ∈ B, q t) ≤ ε*(∑ t ∈ A, g t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    swap
    · exact ⟨∅,∅,by simp [Recovers,not_nonempty_iff_eq_empty.mp hn]⟩
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image T hn
    let v := j+T j
    let I := zone j (T j)
    let J := Ico v (v+buffer s*T j)
    let O := zone j (jump s*T j)
    let U := S \ O
    obtain ⟨hp,hsize,hfit,hn⟩ := ht _ hj
    have hJ : jump s*T j = 2*(buffer s*T j + T j) := by unfold jump; ring
    have hj' : j ∈ O := mem_Ico.mpr (by omega)
    have hu : U ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hj)).2 hj'⟩
    obtain ⟨A,B,hA,hr,hB,h₁,h₂⟩ := ih U hu
      (fun i hi => ht _ (hu.1 hi)) (fun i hi => hs _ (hu.1 hi))
    have hdis : Disjoint I A := by
      refine disjoint_left.mpr fun t h₁ h₂ => ?_
      obtain ⟨i,hi,h₃⟩ := mem_biUnion.mp (hA h₂)
      obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
      have := hmax _ hi
      apply ho
      exact mem_Ico.mpr (by have := mem_Ico.mp h₁; have := mem_Ico.mp h₃; omega)
    have hio : I ⊆ O := by
      intro t ht
      exact mem_Ico.mpr (by have := mem_Ico.mp ht; omega)
    have hjo : J ⊆ O \ I := by
      intro t ht
      simp only [J,O,I,v,zone,mem_sdiff,mem_Ico] at *
      omega
    have small (f : ℕ → ℝ) (hfg : ∀ i, f i ≤ g i) :
        ∑ t ∈ O \ I, f t ≤ ε*∑ t ∈ I, g t := by
      have he := hs j hj
      have hu := sum_le_sum (s := O \ I) fun t _ => hfg t
      rw [sum_sdiff_eq_sub (f := g) hio] at hu
      unfold O I at *
      linarith only [he,hu]
    refine ⟨I ∪ A,J ∪ B,?_,?_,?_,?_,?_⟩
    · refine union_subset (fun t h => mem_biUnion.mpr ⟨j,hj,h⟩) ?_
      intro t ht
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp (hA ht)
      exact mem_biUnion.mpr ⟨i,hu.1 hi,h⟩
    · intro t ht x y he hxy
      rcases mem_union.mp ht with hi|ha
      · have hv : t < v := (mem_Ico.mp hi).2
        have hvt : v ≤ s := by unfold v; omega
        have h₀ := tag_prefix (mem_Ico.mp hi).1 he
        exact tag_prefix hv (follow_recover hp hsize hvt (by unfold v; omega)
          (by unfold v; omega) h₀ (fun i hi => hxy _ (mem_union_left _ hi)))
      exact hr _ ha _ _ he (fun i hi => hxy _ (mem_union_right _ hi))
    · intro t ht
      rcases mem_union.mp ht with hi|hb
      · have := (mem_Ico.mp hi).2
        unfold v at *
        omega
      exact hB _ hb
    · have ho := up hh (show S ∩ O ⊆ O from inter_subset_right)
      have hi := small h (fun i => by rw [hg]; exact le_add_of_nonneg_right (hq _))
      rw [sum_sdiff_eq_sub hio] at hi
      have he : (∑ t ∈ S ∩ O, h t) + ∑ t ∈ U, h t = ∑ t ∈ S, h t :=
        sum_inter_add_sum_sdiff S O h
      rw [sum_union hdis,sum_union hdis]
      linarith only [h₁,ho,hi,he]
    · have hi := (up hq hjo).trans (small q (fun i => by rw [hg]; exact le_add_of_nonneg_left (hh _)))
      have he := sum_union_inter (s₁ := J) (s₂ := B) (f := q)
      rw [sum_union hdis]
      linarith only [hi,h₂,he,sum_nonneg (s := J ∩ B) fun t _ => hq t]

theorem clusters (hh : ∀ i, 0 ≤ h i) (hq : ∀ i, 0 ≤ q i)
    (hm : ∑ t ∈ range n, (h t + q t) ≤ M)
    (hn : n ≤ s) (hs : 2*jump s^d+2 < s)
    (hS : ∀ j ∈ S, c ≤ h j ∧ j + jump s^d + 5 ≤ n)
    (he : 0 ≤ ε) (hd : M < (1+ε)^d*c) :
    ∃ A B, A ⊆ range n ∧ Recovers s A B ∧ (∀ t ∈ B, t+5 ≤ n) ∧
      (∑ t ∈ S, h t) ≤ (∑ t ∈ A, h t) + ε*M ∧ ∑ t ∈ B, q t ≤ ε*M := by
  let g := fun t => h t + q t
  have hg (t) : 0 ≤ g t := add_nonneg (hh t) (hq t)
  choose! T hp ht hu using fun j hj => zoom (s := s) hg hm
    ((hS j hj).1.trans (le_add_of_nonneg_right (hq j))) (by have := (hS j hj).2; omega) he hd
  have hl (j) (hj : j ∈ S) : T j ≤ jump s^d :=
    (Nat.le_mul_of_pos_left _ (by linarith [jump_large s] : 0 < jump s)).trans (ht _ hj)
  obtain ⟨A,B,hA,hr,hB,h₁,h₂⟩ := greedy hh hq (fun i => show g i = _ from rfl) S
    (fun j hj => ⟨hp _ hj,by have := hl _ hj; omega,
      by have := ht _ hj; have := (hS j hj).2; omega,hn⟩) hu
  have ha : A ⊆ range n := by
    intro t h
    obtain ⟨j,hj,ht⟩ := mem_biUnion.mp (hA h)
    have := (mem_Ico.mp ht).2
    have := (hS j hj).2
    have := hl _ hj
    exact mem_range.mpr (by omega)
  have hc := mul_le_mul_of_nonneg_left ((up hg ha).trans hm) he
  exact ⟨A,B,ha,hr,hB,h₁.trans (add_le_add le_rfl hc),h₂.trans hc⟩

end

/-! ## Information outside the common restart blocks -/

section
open scoped Classical

variable {Ω : Type} [Fintype Ω] {s l n a b H : ℕ} {x : Ω → ℝ} {C : ℝ}

omit [Fintype Ω] in
theorem Fixed.image {T : Finset Ω} (h : Fixed T (tag a ∘ x)) :
    Fixed (T.image x) (tag a) := by
  intro u hu v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact h i hi j hj

namespace Law
variable (μ : Law Ω)

theorem interval (hab : a ≤ b)
    (h : ∀ T : Finset Ω, Fixed T (tag a ∘ x) → Kraft T (tag b ∘ x) (fun _ => C)) :
    ∑ t ∈ Ico a b, μ.inc x t ≤ C := by
  rw [μ.inc_sum x hab,sub_le_iff_le_add',← μ.mean_const C]
  exact μ.conditional h

theorem step (x : Ω → ℝ) (a : ℕ) : μ.inc x a ≤ 5 := by
  have h := μ.interval (x := x) (Nat.le_succ a) (C := 2*(↑(a+1-a:ℕ):ℝ)+3)
    fun T ht => (extend_tag (Nat.le_succ a) ht.image).of_map x
      (fun _ hu => mem_image_of_mem x hu)
  norm_num at h; exact h

theorem gap (hab : a ≤ b) (hb : b ≤ n)
    (hp : ∀ u, ∀ t ∈ Ico a b, Pass s n (x u) t) :
    ∑ t ∈ Ico a b, μ.inc x t ≤ 3 := by
  apply μ.interval hab
  intro T ht
  have he : ∀ y ∈ T.image x, ∀ t ∈ Ico a b, Pass s n y t := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact hp u
  exact (pass_tag hab hb ht.image he).of_map x (fun _ hu => mem_image_of_mem x hu)

theorem gaps [Nonempty Ω] {w : List ℕ} (ht : ∀ u, Trace s H (x u) n w) :
    ∑ t ∈ range n \ slots H n w, μ.inc x t ≤ 8*(w.length+1) := by
  induction w generalizing n with
  | nil =>
    rw [show range n \ slots H n [] = Ico 0 (n-H) by
      ext; simp [slots,lastBlock]; omega]
    exact (μ.gap (Nat.zero_le _) (Nat.sub_le n H) (s := s)
      (fun u => by simpa [Trace] using ht u)).trans (by norm_num)
  | cons a w ih =>
    simp only [Trace] at ht
    have ha := (ht (Classical.arbitrary Ω)).1
    have hi := ih (fun u => (ht u).2.2.2)
    have hg := μ.gap (show a+1 ≤ n-H by omega) (Nat.sub_le n H)
      (fun u => (ht u).2.2.1)
    have hs : slots H a w ⊆ range a := (ht (Classical.arbitrary Ω)).2.2.2.fits.inside
    rw [show range n \ slots H n (a::w) =
        (range a \ slots H a w) ∪ Ico a (n-H) by
          apply Finset.ext; intro i
          have : i ∈ slots H a w → i < a := fun h => mem_range.mp (hs h)
          by_cases hu : i ∈ slots H a w
          · have := this hu; simp [slots,lastBlock,hu]; omega
          simp [slots,lastBlock,hu]; omega,
        sum_union (disjoint_left.mpr fun _ h h' =>
          (mem_range.mp (mem_sdiff.mp h).1).not_ge (mem_Ico.mp h').1),
        ← sum_Ico_consecutive _ (Nat.le_succ a) (by omega)]
    simp
    linarith [μ.step x a]

end Law


theorem suffix_close {y : ℝ} (hl : l < n) {u : ℤ}
    (he : |tern n y - u * (3:ℝ)^(n-l)| ≤ 1) :
    |tern n y - tag l y * (3:ℝ)^(n-l)| ≤ 1 := by
  suffices tag l y = u by rwa [this]
  have hp : (3:ℝ) ≤ 3^(n-l) := le_self_pow₀ (by norm_num) (by omega)
  rw [show tern n y = tern l y * 3^(n-l) by
    simp [tern,mul_assoc,← pow_add,Nat.add_sub_of_le hl.le],← sub_mul,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 3^(n-l))] at he
  have ha : |tern l y - u| < 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (tern l y - u))]
  exact round_eq_iff.mpr (by obtain ⟨_,_⟩ := abs_lt.mp ha; constructor <;> linarith)

theorem Law.suffix (μ : Law Ω) (hl : l ≤ n)
    (he : ∀ u, |tern n (x u) - tag l (x u) * (3:ℝ)^(n-l)| ≤ 1) :
    ∑ t ∈ Ico l n, μ.inc x t ≤ 5 := by
  apply μ.interval hl
  intro T ht
  suffices Kraft (T.image x) (tag n) (fun _ => 5) from
    this.of_map x (fun _ hu => mem_image_of_mem x hu)
  apply kraft_card
  intro U hu hi
  have hc : U.card ≤ 2+2 := by
    refine tag_card (fun y hy z hz => ?_) hi
    obtain ⟨i,h₁,rfl⟩ := mem_image.mp (hu hy)
    obtain ⟨j,h₂,rfl⟩ := mem_image.mp (hu hz)
    have h := he i
    rw [show tag l (x i) = tag l (x j) from ht i h₁ j h₂] at h
    rw [← abs_of_pos (by positivity : 0 < (3:ℝ)^n),← abs_mul,sub_mul]
    change |tern n (x i) - tern n (x j)| ≤ _
    push_cast
    exact abs_le.mpr (by obtain ⟨_,_⟩ := abs_le.mp h; obtain ⟨_,_⟩ := abs_le.mp (he j)
                         constructor <;> linarith)
  exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith [add_one_le_exp 5])

end

/-! ## Selecting a large family with common restart positions -/

section
open scoped Classical

variable {Ω α : Type} {s n l H : ℕ} {R C V : ℝ}

theorem Kraft.fiber {S : Finset Ω} {X : Ω → α}
    (h : Kraft S X (fun _ => C)) (hc : exp (C+R) < S.card) :
    ∃ T ⊆ S, Fixed T X ∧ exp R < T.card := by
  by_contra! he
  have hu : Kraft S id (fun _ => C+R) := h.bind fun T ht hf =>
    kraft_card fun U hu _ => (Nat.cast_le.mpr (card_le_card hu)).trans (he T ht hf)
  have hh := hu S (Subset.refl _) (Set.injOn_id _)
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at hh
  exact hc.not_ge hh

structure Selected [Fintype Ω] (s l n : ℕ) (V R : ℝ) (x : Ω → ℝ) (U : Finset ℕ)
    : Prop extends Family s n R x where
  first : Fixed univ (tag 0 ∘ x)
  sites : U.card ≤ V*R
  outside : ∀ μ : Law Ω, ∑ t ∈ range n \ U, μ.inc x t ≤ R/10000
  suffix : ∀ μ : Law Ω, ∑ t ∈ Ico l n, μ.inc x t ≤ 5
  size : exp (1001/1000*R) ≤ Fintype.card Ω
  cheap : ∀ u, expense s n (x u) ≤ R+1

theorem select {r : ℕ} (h : Budget (1/10^10) C H) (hl : l < n)
    (hr : R = r) (hr₀ : 1000000 ≤ R) (hb : C*(level n+1) ≤ R/10^7)
    (hc : exp (197/196*R) < (prefixes s l n r).card) :
    ∃ (T : Finset ℕ) (x : ↥T → ℝ) (U : Finset ℕ), Selected s l n H R x U := by
  let S := prefixes s l n r
  let y := fun a : ℕ => (a:ℝ)/3^n
  have hy (a) : tern n (y a) = a := div_mul_cancel₀ _ (by positivity)
  have unit (a) (ha : a ∈ S) : y a ∈ Set.Icc (0:ℝ) 1 := by
    have ht := (mem_Ico.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    exact ⟨by unfold y; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast ht.le)⟩
  have cheap (a) (ha : a ∈ S) : expense s n (y a) ≤ R+1 := by
    rw [hr,← (mem_filter.mp ha).2]
    exact (Nat.lt_floor_add_one _).le
  have cap (a) (ha : a ∈ S) : load s (range n) (y a) ≤ 100*R := by
    unfold load
    linarith [(toll_bounds s n (y a)).2,activity_le (s := s) (le_refl n) (y a),cheap a ha]
  have feeBound (a) (ha : a ∈ S) :
      C*(level n+1) + 1/10^10 * fee s n (scan s H n (y a)) ≤ R/10^6 := by
    have he := cap a ha
    unfold load at he
    linarith [(traced s H n (y a)).fee_le]
  have zero : Kraft S (tag 0 ∘ y) (fun _ => 4) := by
    have hh : Kraft (S.image y) (tag 0) (fun _ => 4) := by
      apply kraft_card
      intro T ht hi
      have hu (x) (hx : x ∈ T) : x ∈ Set.Icc (0:ℝ) 1 := by
        obtain ⟨a,ha,rfl⟩ := mem_image.mp (ht hx)
        exact unit a ha
      have hu' : T.card ≤ 1+2 := by
        apply tag_card _ hi
        intro x hx z hz
        simp only [pow_zero,mul_one,Nat.cast_one]
        exact abs_le.mpr (by obtain ⟨_,_⟩ := hu x hx; obtain ⟨_,_⟩ := hu z hz
                             constructor <;> linarith)
      exact (Nat.cast_le.mpr hu').trans (by push_cast; linarith [add_one_le_exp 4])
    exact hh.of_map y (fun _ ha => mem_image_of_mem y ha)
  obtain ⟨W,hw,h₀,hc'⟩ := zero.fiber (R := R/10^6 + 1001/1000*R)
    ((exp_le_exp.mpr (by linarith)).trans_lt hc)
  have scanBound : Kraft W (scan s H n ∘ y) (fun _ => R/10^6) := by
    refine ((h.kraft s n (S.image y)).of_map y (fun _ ha => mem_image_of_mem y ha)).weaken hw ?_
    intro a ha
    simp only [Function.comp_apply,listCost]
    exact (sub_le_self _ (by positivity)).trans (feeBound a (hw ha))
  obtain ⟨T,ht,hf,hcT⟩ := scanBound.fiber hc'
  have hm (u : ↥T) := hw (ht u.property)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by exact_mod_cast (exp_pos _).trans hcT)
  let : Nonempty ↥T := ⟨⟨a,ha⟩⟩
  let w := scan s H n (y a)
  have hh (u : ↥T) : Trace s H (y u.val) n w := by
    rw [show w = scan s H n (y u.val) from hf a ha u.val u.property]
    exact traced ..
  have hw' : (w.length:ℝ) ≤ R/10^6 := by
    refine le_trans ?_ ((h.length (traced s H n (y a)).fits s).trans (feeBound a (hw (ht ha))))
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.2.1)
  have size : exp (1001/1000*R) ≤ Fintype.card ↥T := by simpa using hcT.le
  refine ⟨T,fun u => y u.val,slots H n w,
    ⟨⟨by linarith,(exp_le_exp.mpr (by linarith)).trans size,?_,
      fun u => unit _ (hm u),fun u => cap _ (hm u)⟩,
      fun u _ v _ => h₀ _ (ht u.property) _ (ht v.property),?_,?_,?_,size,
      fun u => cheap _ (hm u)⟩⟩
  · intro u v he
    simp [Function.comp,tag,hy] at he
    exact he
  · have he := Nat.cast_le (α := ℝ) |>.mpr (slots_size H n w)
    push_cast at he
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · exact fun μ => (μ.gaps hh).trans (by linarith)
  · intro μ
    apply μ.suffix hl.le
    intro u
    obtain ⟨i,_,hi,_⟩ := (mem_filter.mp (mem_filter.mp (hm u)).1).2
    exact suffix_close hl (u := i) (by rwa [hy])

end

/-! ## A common scan cannot support high entropy over many scales -/
open scoped Classical

variable {Ω : Type} [Fintype Ω] {x : Ω → ℝ} {U : Finset ℕ}
  {s n l d : ℕ} {V R : ℝ}

namespace Selected
variable (h : Selected s l n V R x U) (μ : Law Ω)
include h

theorem charges : ∑ t ∈ range n, μ.avg s x t ≤ 100*R := by
  rw [μ.avg_sum]
  exact μ.mean_le h.cap

theorem site_cost {c : ℝ} (hc : 0 ≤ c) :
    (∑ t ∈ range n, if t ∈ U then c else μ.inc x t) ≤ V*R*c + R/10000 := by
  rw [← sum_inter_add_sum_sdiff _ U]
  refine add_le_add ?_ ?_
  · simp only [sum_ite_of_true (fun i hi => (mem_inter.mp hi).2 : ∀ i ∈ range n ∩ U, i ∈ U),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans h.sites) hc
  simpa only [sum_ite_of_false (fun i hi => (mem_sdiff.mp hi).2 :
    ∀ i ∈ range n \ U, i ∉ U)] using h.outside μ

theorem mass_bound :
    ∑ t ∈ range n, (μ.inc x t + μ.avg s x t) ≤ (110+5*V)*R := by
  rw [sum_add_distrib]
  have hh := le_trans (sum_le_sum (s := range n) (f := μ.inc x)
    (fun t _ => show μ.inc x t ≤ if t ∈ U then 5 else μ.inc x t by
      split; exact μ.step x t; exact le_rfl)) (h.site_cost μ (by norm_num))
  linarith [h.charges μ,h.pos]

theorem heavy (hl : l ≤ n) (hr : 1000000 ≤ R) (hv : 0 ≤ V)
    (hh : R/4 ≤ μ.bits (tag n ∘ x)) :
    R/6 ≤ ∑ t ∈ range l with 1/(100*(V+1)) ≤ μ.inc x t, μ.inc x t := by
  let c := 1/(100*(V+1))
  have hc : 0 ≤ c := by unfold c; positivity
  have hu := h.site_cost μ hc
  have hw : V*R*c ≤ R/100 := by
    unfold c
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs := sum_le_sum (s := (range l).filter (fun t => ¬c ≤ μ.inc x t)) (f := μ.inc x)
    (fun t ht => show μ.inc x t ≤ if t ∈ U then c else μ.inc x t by
      split; exact (not_le.mp (mem_filter.mp ht).2).le; exact le_rfl)
  have ht := hs.trans (sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (range_mono hl)) fun t _ _ => by
      split; exact hc; exact μ.inc_nn x t)
  rw [← μ.inc_all h.first,← sum_range_add_sum_Ico _ hl,
    ← sum_filter_add_sum_filter_not _ (fun t => c ≤ μ.inc x t)] at hh
  change R/6 ≤ ∑ t ∈ range l with c ≤ μ.inc x t, μ.inc x t
  linarith only [hu,hw,ht,hh,h.suffix μ,hr]

end Selected

theorem scale_obstruction (wc : WindowCount) (hv : 0 ≤ V) :
    ∃ ε M : ℝ, 0 < ε ∧ 1 ≤ M ∧
    ∀ {Ω : Type} [Fintype Ω] {x : Ω → ℝ} {U s l n R d},
      Selected s l n V R x U → 1000000 ≤ R → M*(level n+1) ≤ R →
      n ≤ s → 2*jump s^d+2 < s → l+jump s^d+5 ≤ n →
      (110+5*V)*R < (1+ε)^d*(1/(100*(V+1))) → False := by
  obtain ⟨K,M,hm,hk⟩ := small_sum wc (by norm_num : (0:ℝ) < 1/100)
  let ε := 1/(100*(2+928*(K:ℝ)^2)*(110+5*V))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,M,he,hm,?_⟩
  intro Ω _ x U s l n R d h hr hm' hn hs hl hd
  obtain ⟨k,hk₁,hk₂,μ,hh,hu⟩ := hk h.toFamily hm'
  have ht := h.heavy μ (by omega) hr hv hh
  obtain ⟨A,B,ha,hrec,hb,h₁,h₂⟩ := clusters (μ.inc_nn x) (μ.avg_nn s x)
    (h.mass_bound μ) hn hs (S := (range l).filter fun t => 1/(100*(V+1)) ≤ μ.inc x t)
    (fun t h => ⟨(mem_filter.mp h).2,by have := mem_range.mp (mem_filter.mp h).1; omega⟩)
    he.le hd
  have hh' := recovered_entropy μ hrec ha hb h.first (R := R/100) hk₁ (by linarith only [hu])
  have ht' : (2+928*(k:ℝ)^2)*(ε*((110+5*V)*R)) ≤ R/100 := by
    calc
      _ ≤ (2+928*(K:ℝ)^2)*(ε*((110+5*V)*R)) := by gcongr
      _ = _ := by unfold ε; field_simp
  linarith only [ht,h₁,hh',ht',hr,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 1+928*(k:ℝ)^2 by positivity)]

end Erdos125.Scan
