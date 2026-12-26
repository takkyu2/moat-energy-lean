module

public import Moat.CrestMass

/-! # Localize the commutator on the first leg at fixed total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Prism

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {I J : Type} [Fintype I] [Fintype J] {M : Family L I J}

theorem total_pad (hz : Buffer Z Y) (l P : Site L) :
    ∑ q, pad Z Y l (P-q) ≤ 4*Z.card := by
  rw [show (∑ q, pad Z Y l (P-q)) = ∑ q, pad Z Y l q from
    (Equiv.subLeft P).sum_comp (pad Z Y l)]
  simp only [pad,←sum_div]
  rw [sum_comm]
  have hx (z : Site L) :
      (∑ q, ∑ b ∈ Y, if l+z-b = q then (1:ℝ) else 0) = Y.card := by
    rw [sum_comm]
    simp
  simp only [hx,sum_const,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hz.1.ne']
  exact hz.2.1

theorem phase (hz : Buffer Z Y) {g : B → I → Site L → ℝ} (P : Site L)
    {A : Site L → ℝ} (ho : ∀ (l : B) q, pad Z Y l (P-q) ≠ 0 → ∑ i, (g l i q)^2 ≤ A l ^ 2)
    (ha : ∑ l ∈ B, (A l)^2 ≤ a) :
    phaseVolume (fun l : B => pad Z Y l) g P ≤ 4*Z.card*a := by
  rw [←sum_coe_sort B (fun l => A l^2)] at ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 4*Z.card))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_pad hz l P) (sq_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun q _ => ?_
  by_cases he : pad Z Y l (P-q) = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_left (ho l q he) (pad_nonneg ..)

theorem tight (hz : Padded r Z) :
    ∃ Y, Buffer Z Y ∧ ∀ l P q, pad Z Y l (P-q) ≠ 0 → gap (l+q) P ≤ 12*r := by
  obtain ⟨hs,Y,hy⟩ := hz
  let X := Z.biUnion (fun u => Z.image (u+·))
  have hx : X ⊆ Y := by
    intro b hb
    obtain ⟨u,hu,hb⟩ := mem_biUnion.mp hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact hy.2.2 u hu v hv
  refine ⟨X,⟨hy.1, (Nat.cast_le.mpr (card_le_card hx)).trans hy.2.1, ?_⟩, ?_⟩
  · exact fun u hu v hv => mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,hv,rfl⟩⟩
  intro l P q he
  by_contra hn
  apply he
  unfold pad
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun z hz => sum_eq_zero fun b hb => ?_))
  obtain ⟨u,hu,hb⟩ := mem_biUnion.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  refine ite_eq_right fun hn' => hn ?_
  have he' : l+q+z = P+u+v := by
    rw [sub_eq_iff_eq_add] at hn'
    rw [add_right_comm,hn']
    abel
  have ha := gap_tiny (l+q) (hs.2.1 z hz)
  rw [he',gap_comm] at ha
  linarith only [ha,gap_tiny P (hs.2.1 u hu),gap_tiny (P+u) (hs.2.1 v hv),
    gap_tri (l+q) (P+u+v) P,gap_tri (P+u+v) (P+u) P]

end Prism
end Moat
