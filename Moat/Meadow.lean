module

public import Moat.DewNear

/-! # The two ends of the thin shell at two angular widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Meadow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


structure Caps (L N : ℕ) (δ d A h : ℝ) : Prop extends Seam.Scales L N δ d h where
  wide : 8*d ≤ A
  bound : A ≤ 1/8000
  short : 100000000*h ≤ A^2
  few : (N:ℝ) ≤ h*volume L

omit [NeZero L] in
theorem Caps.posA (p : Caps L N δ d A h) : 0 < A :=
  by linarith only [p.toScales.pos,p.wide]

omit [NeZero L] in
theorem Caps.depth (p : Caps L N δ d A h) : h ≤ d :=
  p.toScales.sq.trans p.toScales.lt

theorem side (p : Caps L N δ d A h) (hk : k ∈ 𝑬) :
    (|Chords.s k.2| ≤ d ∧ 1/2 ≤ |Chords.s k.1|) ∨
    (|Chords.s k.1| ≤ d ∧ 1/2 ≤ |Chords.s k.2|) := by
  rcases tips p.delta p.start (by linarith only [p.small]) p.narrow hk with h₁|h₁
  · refine Or.inl ⟨h₁,?_⟩
    have hu := EdgeMask.axial_cos (q:=k) (d:=h) (η:=1/2)
      (mem_shell.mp (edges_subset L _ _ hk)) (by linarith only [p.small,h₁])
      (by linarith only [p.depth,p.small]) le_rfl
    have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs] at he ⊢
    linarith only [he,cs k.1]
  exact Or.inr h₁

theorem wide_eq (p : Caps L N δ d A h) (k : Site L) (hk : k ∈ 𝑬) :
    innerCut L A h k = 𝑋 k := by
  have hd := p.toScales.pos
  simp only [innerCut,cut,ite_eq_left (edges_subset L _ _ hk),near]
  rcases side p hk with he|he
  · rw [shade_core hd he.1,shade_core p.posA (by linarith only [p.wide,he.1,hd])]
  rw [shade_off hd (by linarith only [p.small,he.2]),
    shade_off p.posA (by linarith only [p.bound,he.2])]

theorem far_eq (p : Caps L N δ d A h) (hd : d ≤ t) (ht : t ≤ A)
    (k : Site L) (hk : k ∈ 𝑬) : outerCut L t h k = 𝑌 k := by
  have hh := edges_subset L _ _ hk
  have hu : turn L k ∈ shell L h := by rw [mem_shell,turn_g];exact mem_shell.mp hh
  have hp := p.toScales.pos
  have hv : 0 < 8*t := by linarith
  rw [←Reed.turn_cap,Function.comp_apply,outerCut,innerCut,cut,cut,ite_eq_left hh,
    ite_eq_left hu,far,near,near,show (turn L k).2 = k.1 from rfl]
  rcases side p hk with he|he
  · rw [shade_core hv (by linarith only [he.1,hd,hp]),
      shade_off hp (show 2*d ≤ |Chords.s k.1| by linarith only [he.2,p.small]),sub_self]
  rw [shade_off hv (by linarith only [he.2,p.bound,ht]),shade_core hp he.1,sub_zero]

end Meadow
end Moat
