module

public import Moat.TrackPatch

/-! # Localization to finitely many possible directions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Track
open Moat.Chords Moat.Localized Moat.Spectral Moat.Dual
variable {L H : ℕ} [NeZero L] {I : Type} [Fintype I]
    {c p k q z : Site L} {Z S R : Finset (Site L)}
    {T : Family L Unit I} {ψ : Wave (Site L)}
    {a b d r t s u v w A D : ℝ}


variable {C : Site L → Finset (Site L)} {W : Site L → Site L → I → ℝ}
    {e : Site L → ℝ} {B : ℝ}


def Visible (Z S R : Finset (Site L)) (W : Site L → Site L → I → ℝ)
    (p q : Site L) := q ∈ R ∧ ∃ k ∈ S, ∃ z ∈ Z, k+q+z=p ∧ ∃ i, W p q i ≠ 0

def candidates (H : ℕ) (Z S R : Finset (Site L)) (W : Site L → Site L → I → ℝ)
    (p : Site L) :=
  univ.filter fun c => ∃ q, Visible Z S R W p q ∧ Offset H c q

def Cluster (V : Site L → Prop) (b u : ℝ) :=
  ∃ K : Finset (Site L), K.card ≤ 16 ∧ ∀ q, V q → ∃ k ∈ K, gap q k ≤ b*u

omit [Fintype I] in
theorem reads (H : ℕ) (Z S R : Finset (Site L)) (W : Site L → Site L → I → ℝ) :
    Reads H (candidates H Z S R W) Z S R W := by
  intro k hk q hq z hz i hi c hc
  exact mem_filter.mpr ⟨mem_univ _,q,⟨hq,k,hk,z,hz,rfl,i,hi⟩,(mem_filter.mp hc).2⟩

omit [Fintype I] in
theorem Grid.choices (hh : Grid L H u) (hu : 0 < u) (hl : 1 ≤ u*L) (hb : 1 ≤ b)
    (hc : Cluster (Visible Z S R W p) b u) :
    ((candidates H Z S R W p).card:ℝ) ≤ 10^9*b^2*H^2 := by
  obtain ⟨K,hK,h⟩ := hc
  have ht : candidates H Z S R W p ⊆ K.biUnion (fun k => Track.ball k (65*b*u)) := by
    intro c hc
    obtain ⟨q,hq,he⟩ := (mem_filter.mp hc).2
    obtain ⟨k,hk,hg⟩ := h q hq
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,by
      linarith only [gap_tri c q k,gap_comm q c,hh.off he,hg,mul_le_mul_of_nonneg_right hb hu.le]⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun k _ => hh.ball hu hl (by linarith : 1 ≤ 65*b) k)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hK' : (K.card:ℝ) ≤ 16 := by exact_mod_cast hK
  linarith only [mul_le_mul_of_nonneg_right hK' (show 0 ≤ b^2*H^2 by positivity),
    show 0 ≤ b^2*H^2 by positivity]

def Control (H : ℕ) (W : Site L → Site L → I → ℝ) (p c : Site L) (A : ℝ) :=
  ∀ x y : Ix H, ∑ i, diff c x y (fun q => W p q i)^2 ≤ A

theorem apply_grid (hh : Grid L H u) (ht : 0 < t) (hl : 1 ≤ t*L)
    (htu : t ≤ u) (hr : R ⊆ shell L t) (hz : 0 < (Z.card:ℝ)) (hm : Free T)
    (hu : ‖ψ‖ = 1) (hb : 1 ≤ b)
    (hc : ∀ p, Cluster (Visible Z S R W p) b u) (hA : 0 ≤ A)
    (hw : ∀ p q, Visible Z S R W p q → ∀ c, Offset H c q → Control H W p c A)
    (hg : ∀ c, Lens.cover Z (Lens.one (box H c R)) e D) :
    (rect (bundle ψ T (smear Z (mask W))) S R)^2 ≤
      occ ψ S * (16*(10^9*b^2)*A*(2*(51200*u*t*volume L) + D*Lens.amount ψ R e)) := by
  have h₀ := ht.trans_le htu
  have hv := volume_pos L
  have hp := hl.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg _))
  refine estimate hh.pos hh.small hz hm hu (reads H Z S R W) (by positivity)
    (fun p => hh.choices h₀ hp hb (hc p)) hA ?_ hg (hh.area ht hl htu hr) (by positivity)
  intro p c he
  obtain ⟨q,hq,hc⟩ := (mem_filter.mp he).2
  exact hw p q hq c hc

end Track
end Moat
