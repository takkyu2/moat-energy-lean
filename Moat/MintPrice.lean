module

public import Moat.MintDiag

/-! # Endpoint model substitution with a tunable error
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

def penalty (τ β R a W V X U Y : ℝ) :=
  τ*(32/β*V) + (1+1/τ)*(32/β*X) +
  2*((1/τ)*(32/β*X) + τ*(36*R^2/β^2*U)) +
  2*(τ*(32/β*V) + 1/τ*(36*R^2/β^2*Y)) +
  (τ*(32/β*W) + 1/τ*(36*R^2/β^2*W)) + a*W

variable {Y : Site L → Site L → E}

set_option maxHeartbeats 500000 in
theorem price (ht : 0 < τ) (hb : 0 < β) (hR : 0 < R) (hu : R ≤ 1/2)
    (hl : 1 ≤ R*L) (hl' : 1 ≤ β*L) (hW : Near R β W) (hV : Near R β V)
    (σ a : ℝ) (U Y : Site L → Site L → E) :
    diagonal σ W + 4*Anise.signed σ W U + 2*Lime.exchange σ W W + contact a W ≤
      diagonal σ V + 4*Anise.signed σ V Y +
      penalty τ β R a (𝑴 W) (𝑴 V) (𝑴 (W-V)) (𝑴 U) (𝑴 (U-Y)) := by
  have h₁ := mixed (one_div_pos.mpr ht) hb hR hu hl hl' (diff hW hV) σ U
  rw [one_div_one_div] at h₁
  have h₂ := mixed ht hb hR hu hl hl' hV σ (U-Y)
  have h₃ := mixed ht hb hR hu hl hl' hW σ W
  rw [homogeneous,penalty]
  linarith only [h₁,h₂,h₃,change σ W U V Y,Mint.compare ht hb hl' hW hV σ]

end Mint
end Moat
