module

public import Moat.SliceFace
public import Moat.SliceJoin

/-! # All trace pairs that contain one designated leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem third (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → p ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) :
    Duet.second (face Q (both A)) ≤ C*total Q A ∧
    Duet.second (face Q (bc A)) ≤ C*total Q A ∧
    Duet.second (face Q (across A)) ≤ C*total Q A := by
  have h₁ : Duet.second (face Q (both A)) ≤ C*total Q (both A) :=
    face_area (fun k l p q ht => hA p q k l (by rw [←ht];abel)) hs
  have h₂ : Duet.second (face Q (bc A)) ≤ C*total Q (bc A) :=
    face_other (fun k l p q ht => hA k p l q (by rw [←ht];abel)) hs
  have h₃ : Duet.second (face Q (across A)) ≤ C*total Q (across A) :=
    face_other (fun k l p q ht => hA p k l q (by rw [←ht];abel)) hs
  simp only [both,ac,bd,across,total_ab,total_bc,total_cd] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem fourth (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → q ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) :
    Duet.second (face Q (back A)) ≤ C*total Q A ∧
    Duet.second (face Q (along A)) ≤ C*total Q A := by
  have h₁ : Duet.second (face Q (back A)) ≤ C*total Q (back A) :=
    face_other (fun k l p q ht => hA p k q l (by rw [←ht];abel)) hs
  have h₂ : Duet.second (face Q (along A)) ≤ C*total Q (along A) :=
    face_other (fun k l p q ht => hA k p q l (by rw [←ht];abel)) hs
  simp only [back,both,ac,bd,along,total_ab,total_bc,total_cd] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem two_legs (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → p ∈ s ∧ q ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) :
    Duet.second (remainder Q A) ≤ 80*(C*total Q A) := by
  obtain ⟨h₁,h₂,h₃⟩ := third (A:=A) (Q:=Q) (fun _ _ _ _ he ha => (hA _ _ _ _ he ha).1) hs
  obtain ⟨h₄,h₅⟩ := fourth (A:=A) (Q:=Q) (fun _ _ _ _ he ha => (hA _ _ _ _ he ha).2) hs
  exact (rem_bound h₁ h₂ h₄ h₃ h₅).trans_eq (by ring)

end Slice
end Moat
