module

public import Moat.PineFar
public import Moat.PinePair

/-! # The smooth remote response with its two explicit errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pine
open Moat.Chords Moat.Shear Moat.Across Moat.Spectral Moat.Dual Moat.Record Moat.EdgeMask
variable {L N j n : ℕ} [NeZero L] {X : Finset (Site L)} {k : Site L}
    {T U : Tag L} {ψ : Wave (Site L)} {f g₀ : Site L → ℝ}
    {ν α μ t ε σ r s d ξ : ℝ}
local notation "𝑉" => volume L
local notation "𝚫" => (2*(n:ℝ)*μ)
local notation "𝑨" => (1024*10*10*𝚫/α)
local notation "𝑭" => Vane.far X n α (2*t)

def shift (ψ : Wave (Site L)) (α t ν Δ : ℝ) :=
  16*(36*cost ψ t + 4*(1024*10*10*Δ/α)*ν*volume L)

theorem move (hx : 0 < (X.card:ℝ)) (hu : ∀ v ∈ X, gap v 0 ≤ μ)
    (ha : 0 < α) (hμ : 0 < μ) (ht : 𝚫 ≤ t)
    (hψ : State .hard N ψ) (hs : Screen.Limited T 16)
    (ht' : 0 < t) (hl : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*𝑉)
    (hv : 0 < ν) (hv' : ν ≤ 1) (hb : (N:ℝ) ≤ ν^2*𝑉) :
    |P ψ T 𝑭 𝑭-Meadow.square ψ T (remote α) t| ≤ shift ψ α t ν 𝚫 := by
  have hT := hs.solo (by norm_num)
  have h₁ := Meadow.variation hψ hT (Vane.far_unit X n α (2*t)) ht' hl hn
    (show t ≤ 3*t by linarith)
  have h₂ := compare hψ hT (UnitMask.cut (Vane.far_unit X n α (2*t)))
    (UnitMask.cut (remote_unit α)) hb hv hv' (by positivity : 0 ≤ 𝑨) (far_low hx hu ha ht)
  rw [Meadow.square,far_radial hu ht,Meadow.square] at h₁
  rw [Meadow.square,shift,Screen.P_divided (by norm_num : (0:ℝ) < 16) ψ T,
    Screen.P_divided (by norm_num : (0:ℝ) < 16) ψ T]
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (P ψ (Screen.divided 16 T) (cut (shell L t) 𝑭)
      (cut (shell L t) 𝑭)) _).trans (add_le_add h₁ h₂)) (by norm_num)

end Pine
end Moat
