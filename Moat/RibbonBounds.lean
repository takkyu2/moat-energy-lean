module

public import Moat.RibbonPacket

/-! # Uniform packet estimates on a low shell, before and after translation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet


theorem paid_few (hz : Frame r Z) (g : Site L → ℝ) (k : Site L) :
    Few (8000000*Z.card) (fun i => paid (tip r Z g) i k) := by
  simpa only [paid,mul_comm] using (tip_count hz g k).prod (fun _ => G k)

theorem plain (hz : Frame r Z) (hg : Arm r τ g) (S : Finset (Site L)) :
    Bounded Z S 128 (tip r Z g) :=
  ⟨fun k _ => (show ((univ.filter fun i => tip r Z g i k ≠ 0).card:ℝ) ≤ 8000000*Z.card
    from tip_count hz g k).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)),
    fun i k _ => tip_size hz hg i k⟩

theorem paid_bound (hz : Frame r Z) (hg : Arm r τ g) (hs : S ⊆ shell L t) :
    Bounded Z S (128*t) (paid (tip r Z g)) := by
  refine ⟨fun k _ => (show ((univ.filter fun i => paid (tip r Z g) i k ≠ 0).card:ℝ) ≤
    8000000*Z.card from paid_few hz g k).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)),?_⟩
  intro i k hk
  rw [paid,abs_mul,abs_G]
  exact (mul_le_mul (tip_size hz hg i k) (show height k ≤ t from mem_shell.mp (hs hk))
    (height_nonneg _) (by positivity)).trans_eq (by ring)

theorem step_count (hF : ∀ k, Few (8000000*Z.card) (fun i => F i k)) (k z : Site L) :
    Few (10^8*Z.card) (fun i => stepVec F z i k) := by
  refine le_trans (show ((univ.filter fun i => stepVec F z i k ≠ 0).card:ℝ) ≤
      8000000*Z.card+8000000*Z.card from (hF k).sub (hF (k+z))) ?_
  linarith only [Nat.cast_nonneg (α:=ℝ) Z.card]

theorem step_bound (hz : Frame r Z) (hg : Arm r τ g) (hy : Blur τ a Y)
    (he : z ∈ Y) (S : Finset (Site L)) :
    Bounded Z S (10^6*(a/(r*τ))) (stepVec (tip r Z g) z) :=
  ⟨fun k _ => step_count (tip_count hz g) k z,fun i k _ => tip_step hz hg hy he i k⟩

theorem paid_step_bound (hz : Frame r Z) (hg : Arm r τ g) (hy : Blur τ a Y)
    (he : z ∈ Y) (ht : t ≤ r*τ) (hs : S ⊆ shell L t) :
    Bounded Z S (10^7*a) (stepVec (paid (tip r Z g)) z) :=
  ⟨fun k _ => step_count (paid_few hz g) k z,fun i _ hk =>
    paid_step hz hg hy he ((mem_shell.mp (hs hk)).trans ht) i⟩

theorem tip_short (hz : Frame r Z) (hl : 1 ≤ r*L)
    (g : Site L → ℝ) (S : Finset (Site L)) : Short r S (tip r Z g) := by
  intro i k _ he
  linarith only [tip_near hz hl he,hz.1]

theorem paid_short (hz : Frame r Z) (hl : 1 ≤ r*L)
    (g : Site L → ℝ) (S : Finset (Site L)) : Short r S (paid (tip r Z g)) :=
  fun _ _ _ he => (tip_near hz hl (left_ne_zero_of_mul he)).trans (by linarith only [hz.1])

omit [NeZero L] in
theorem short_shift (hh : ∀ i k, F i k ≠ 0 → gap k i ≤ 30*r)
    (hy : Blur τ a Y) (he : z ∈ Y) (ha : a ≤ r*τ)
    (S : Finset (Site L)) : Short r S (stepVec F z) := by
  intro i k _ hn
  have hv : gap (k+z) k ≤ r :=
    (gap_le hy.theta hy.top (hy.shift z he k)).trans ((div_le_iff₀ hy.theta).mpr ha)
  have hr := (gap_nonneg ..).trans hv
  by_cases hx : F i k = 0
  · have hb : F i (k+z) ≠ 0 := fun hc => hn (by rw [stepVec,hx,hc,sub_zero])
    linarith only [gap_comm k (k+z),hv,hh _ _ hb,gap_tri k (k+z) i,hr]
  linarith only [hh _ _ hx,hr]

theorem short_step (hz : Frame r Z) (hl : 1 ≤ r*L) (hy : Blur τ a Y)
    (he : z ∈ Y) (ha : a ≤ r*τ) (g : Site L → ℝ) (S : Finset (Site L)) :
    Short r S (stepVec (tip r Z g) z) :=
  short_shift (fun _ _ h => tip_near hz hl h) hy he ha S

theorem short_paid (hz : Frame r Z) (hl : 1 ≤ r*L) (hy : Blur τ a Y)
    (he : z ∈ Y) (ha : a ≤ r*τ) (g : Site L → ℝ) (S : Finset (Site L)) :
    Short r S (stepVec (paid (tip r Z g)) z) :=
  short_shift (fun _ _ h => tip_near hz hl (left_ne_zero_of_mul h)) hy he ha S

end Ribbon
end Moat
