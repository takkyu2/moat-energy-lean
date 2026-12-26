module

public import Moat.Embed

/-! # Opening the torus at a translated cut with O(N/L) cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace


variable {L K : ℕ} [NeZero L] [NeZero K] {N : ℕ} {u : Repulsion}
    {ψ : Wave (Site L)}

/-- A nonnegative local quantity with a known lattice sum. -/
def saving (ψ : Wave (Site L)) (x : Site L) : ℝ :=
  5 * (‖ann (x + ex L) ψ‖ ^ 2 + ‖ann (x - ex L) ψ‖ ^ 2 +
       ‖ann (x + ey L) ψ‖ ^ 2 + ‖ann (x - ey L) ψ‖ ^ 2 + ‖ann x ψ‖ ^ 2) - ‖ga x ψ‖ ^ 2

theorem stencil_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c d e : E) :
    ‖(1/2 : ℂ) • (a+b+c+d) - e‖ ^ 2 ≤
      5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have hn : ‖(1/2 : ℂ) • (a+b+c+d) - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have hk : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    rw [hk]
    linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d,
      norm_nonneg (a+b+c+d)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  linarith only [sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖a‖-‖c‖), sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖a‖-‖e‖), sq_nonneg (‖b‖-‖c‖), sq_nonneg (‖b‖-‖d‖), sq_nonneg (‖b‖-‖e‖),
    sq_nonneg (‖c‖-‖d‖), sq_nonneg (‖c‖-‖e‖), sq_nonneg (‖d‖-‖e‖)]

omit [NeZero L] in
theorem saving_nonneg (ψ : Wave (Site L)) (x : Site L) : 0 ≤ saving ψ x :=
  sub_nonneg.mpr (stencil_bound _ _ _ _ _)

theorem sum_saving (h : State u N ψ) :
    ∑ x, saving ψ x = 25 * N - kinetic ψ := by
  have a (d : Site L) : ∑ x, ‖ann (x+d) ψ‖ ^ 2 = (N : ℝ) :=
    (Equiv.sum_comp (Equiv.addRight d) (fun x => ‖ann x ψ‖ ^ 2)).trans h.mass
  simp only [saving, sum_neg_distrib, ← mul_sum, sum_add_distrib, sub_eq_add_neg,
    a, h.mass, kinetic]
  ring

/-- At an interior site the four nearest-neighbor displacements intertwine. -/
structure Interior (e : Site L ↪ Site K) (x : Site L) : Prop where
  xp : e (x + ex L) = e x + ex K
  xm : e (x - ex L) = e x - ex K
  yp : e (x + ey L) = e x + ey K
  ym : e (x - ey L) = e x - ey K

def cutAt (e : Site L ↪ Site K) (t : Site L) : Site L ↪ Site K :=
  (Equiv.subRight t).toEmbedding.trans e

omit [NeZero L] [NeZero K] in
@[simp] theorem cutAt_apply (e : Site L ↪ Site K) (t x : Site L) :
    cutAt e t x = e (x-t) := rfl

omit [NeZero L] [NeZero K] in
theorem cut_ann (e : Site L ↪ Site K) (t x : Site L) (ψ : Wave (Site L)) :
    ann (e x) (embedWave (cutAt e t) ψ) = embedWave (cutAt e t) (ann (x+t) ψ) := by
  rw [← embed_ann, cutAt_apply, add_sub_cancel_right]

omit [NeZero L] [NeZero K] in
theorem cut_ga (e : Site L ↪ Site K) (t x : Site L) (h : Interior e x)
    (ψ : Wave (Site L)) :
    ga (e x) (embedWave (cutAt e t) ψ) = embedWave (cutAt e t) (ga (x+t) ψ) := by
  simp only [ga_apply, stencil, ← h.xp, ← h.xm, ← h.yp, ← h.ym, cut_ann,
    map_sub, map_smul, map_add, add_right_comm x t, sub_add_eq_add_sub]

omit [NeZero L] [NeZero K] in
theorem cut_saving (e : Site L ↪ Site K) (t x : Site L) (h : Interior e x)
    (ψ : Wave (Site L)) :
    saving (embedWave (cutAt e t) ψ) (e x) = saving ψ (x+t) := by
  simp only [saving, ← h.xp, ← h.xm, ← h.yp, ← h.ym, cut_ann, cut_ga e t x h,
    embed_norm, add_right_comm x t, sub_add_eq_add_sub]

theorem exists_cut (s : Finset (Site L)) (ψ : Wave (Site L)) :
    ∃ t, (s.card : ℝ) * (∑ x, saving ψ x) ≤ volume L * ∑ x ∈ s, saving ψ (x+t) := by
  have he : ∑ t : Site L, ∑ x ∈ s, saving ψ (x+t) = (s.card : ℝ) * ∑ x, saving ψ x := by
    rw [sum_comm]
    have h (x : Site L) : (∑ t, saving ψ (x+t)) = ∑ y, saving ψ y :=
      Equiv.sum_comp (Equiv.addLeft x) (saving ψ)
    simp_rw [h, sum_const, nsmul_eq_mul]
  have h : (∑ _ : Site L, (s.card : ℝ) * (∑ x, saving ψ x)) ≤
      ∑ t : Site L, volume L * ∑ x ∈ s, saving ψ (x+t) := by
    rw [sum_const, card_univ, card_site, nsmul_eq_mul, ← mul_sum, he]
    simp only [Nat.cast_pow,volume,le_refl]
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨t,ht⟩

theorem cut_trial (h : State u N ψ) (e : Site L ↪ Site K) (s : Finset (Site L))
    (hs : ∀ x ∈ s, Interior e x) (hc : L ^ 2 ≤ s.card + 4 * L) :
    Trial u (Set.range e) N (form u ψ + 100 * (N : ℝ) / L) := by
  obtain ⟨t, ht⟩ := exists_cut s ψ
  let φ := embedWave (cutAt e t) ψ
  have hp := embed_state (cutAt e t) h
  have hb : (∑ x ∈ s, saving ψ (x+t)) ≤ ∑ y, saving φ y :=
    sum_le_sum_of_injOn e e.injective.injOn (subset_univ _)
      (fun x hx => (cut_saving e t x (hs x hx) ψ).ge) (fun y _ _ => saving_nonneg φ y)
  have hv := volume_pos L
  have hg : 0 ≤ ∑ x, saving ψ x := sum_nonneg fun _ _ => saving_nonneg _ _
  have hle : volume L ≤ (s.card : ℝ) + 4 * L := by unfold volume; exact_mod_cast hc
  have ha := (mul_le_mul_of_nonneg_right hle hg)
  rw [add_mul] at ha
  have hbig := ht.trans (mul_le_mul_of_nonneg_left hb hv.le)
  rw [sum_saving h, sum_saving hp] at hbig
  rw [sum_saving h] at ha
  have hk : kinetic φ ≤ kinetic ψ + 100 * (N : ℝ) / L := by
    apply le_of_mul_le_mul_left _ hv
    have he : volume L * (100 * (N : ℝ) / L) = 100 * N * L := by
      have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
      unfold volume
      field_simp
    rw [mul_add,he]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (kinetic_nonneg ψ)]
  refine ⟨φ,hp,(embed_localized _ _).mono ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x-t,rfl⟩
  · have he : pairs φ = pairs ψ := embed_pairs _ _
    rw [form,form,he]
    linarith

end Moat
