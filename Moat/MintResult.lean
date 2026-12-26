module

public import Moat.MintScale
public import Moat.MintBudget

/-! # A uniform physical scale for the replacement with two error coefficients
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mint
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Lime Moat.Anise
local notation "𝑴" => (PairLog.contact 1)

variable {Y : Site L → Site L → E} {b l₀ g H J : ℝ}
local notation "𝛽" => (w/(32*C))
local notation "𝑅" => (8*(C*w))

theorem result (hw : 0 < w) (hc : 0 < C) (ht : 0 < τ) (ha : 0 ≤ a) (hu : 𝑅 ≤ 1/2)
    (hl : 1 ≤ 𝑅*L) (hl' : 1 ≤ 𝛽*L) (hW : Near 𝑅 𝛽 W) (hV : Near 𝑅 𝛽 V)
    (h₁ : 𝑴 W ≤ D*(w*H)) (h₂ : 𝑴 V ≤ D*(w*H)) (h₃ : 𝑴 (W-V) ≤ e*(w*H))
    (h₄ : 𝑴 U ≤ b*J) (h₅ : 𝑴 (U-Y) ≤ g*H+l₀*J) (σ : ℝ) :
    diagonal σ W + 4*Anise.signed σ W U + 2*Lime.exchange σ W W + contact a W ≤
      diagonal σ V + 4*Anise.signed σ V Y +
      (front C τ b l₀ * J + side C τ a w D e g * H) := by
  have hb : 0 < 𝛽 := by positivity
  refine (Mint.price ht hb (by positivity) hu hl hl' hW hV σ a U Y).trans (add_le_add le_rfl ?_)
  rw [←scale hw ht]
  exact Mint.monotone ht hb ha h₁ h₂ h₃ h₄ h₅

end Mint
end Moat
