module

public import Moat.FluxReturn
public import Moat.CompassPlateau

/-! # The reciprocal Jacobian cancels in the discrete spectator sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

open Moat.PairLog Moat.Shear
variable {z : Site L → ℝ} {R : Site L → Site L → ℝ} {A : ℝ}

open Moat.Compass
variable {ρ : ℝ}
local notation "𝜂" => (e*α/10^9)

def charge (a σ w α : ℝ) (v : Site L) := tariff a σ w (transverseMin α v) v

theorem rows (hσ : 0 < σ) (hσ' : σ ≤ 1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (he₀ : e*log (1/w) ≤ 1)
    (hs : Atlas.step L ≤ e*σ) (hm : 1 ≤ σ*L) (hL : 1 ≤ w*L)
    (hα' : α ≤ 1) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q) (hb : b+𝜂 ≤ α)
    (ht : ∀ j h v, Q j h v ≠ 0 → 10^16*PairLog.radius σ v ≤ α^2)
    (hc : ∀ j, tally (charge a σ w α) Q j ≤ B)
    (hf : ∀ k q, |m k q| ≤ 1) (T : Skein.Input L J E) :
    PairLog.weighted a σ (outgoing m (source (collapse W Q) T)) ≤
      (2/𝑉)*(((1+e)*A)*(B*∑ y, ∑ j, ‖T y j‖^2)) := by
  have hη : 𝜂 ≤ e*α := by
    have := s.angle
    linarith only [mul_nonneg he s.angle.le]
  refine returned (R:=fun P _ => jacobian α 𝜂 σ P) hσ hσ' hw hw' he he' he₀ hs hm hL
    s.angle ha (by positivity : 0 ≤ (1+e)*A)
    (transverseMin_pos s.angle hα') ?_ hc ?_ ?_ hf T
  · intro p v i j hi hj
    exact ⟨hQ.active s hb hi hj,jacobian_le ..,hW.cost s hA he hη p⟩
  · exact fun _ _ _ _ _ hj => ht _ _ _ hj
  exact fun _ _ _ _ hi hj => hQ.arc s hi hj

end Flux
end Moat
