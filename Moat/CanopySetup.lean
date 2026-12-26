module

public import Moat.CanopyRounded
public import Moat.CanopyBudget
public import Moat.LarchAttain

/-! # At every small density the auxiliary infimum is attained within any fixed tolerance
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Contour Dilute Ruler
variable {x y v n β Z C M ε : ℝ} {d : Momentum → ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
theorem shape (hz : LogShell.Constants β Z 256) :
    ∀ᶠ n in 𝓵, Bristle.Frame (X n) (P n) (A n) (W n) ∧ A n ≤ F n ∧ 8*A n ≤ F n^2 := by
  filter_upwards [frames hz clock] with n hn
  obtain ⟨s,m⟩ := hn
  exact ⟨m.frame,(Bough.threshold s).le (Bough.trim s),
    ((s.C 8).mul (Bough.threshold s)).le ((Bough.trim s).pow 2)⟩

def value (β Z v : ℝ) (d : Momentum → ℝ) (n : ℝ) :=
  Larch.value (P n) (X n) (A n) (W n) (S n) v β Z d

def repair (β Z v : ℝ) (d : Momentum → ℝ) (n : ℝ) :=
  Larch.penalty (Duet.tip (P n)) (W n) (Larch.change (X n) (A n) (W n) (S n) v β Z d)

theorem input (hz : LogShell.Constants β Z 256) (hv : 0 < v) (hε : 0 < ε) :
    ∃ d, LZ.Profile d ∧ ∀ᶠ n in 𝓵,
      value β Z v d n ≤ S n^4*W n/𝑰 + (Larch.ideal v + ε)*(S n^2*W n^3) ∧
      repair β Z v d n ≤ ε*(S n^2*W n^3) :=
  Larch.attain zero angle fine budget filter_width weighted
    (base.mono fun _ s => (Bough.tone s).pos) clock (shape hz) hz hv hε

theorem norms (hz : LogShell.Constants β Z 256) :
    ∀ᶠ n in 𝓵, 𝑰/2 ≤ Plume.norm (P n) (2*A n) (1/A n) (W n) ∧
      Plume.share (P n) (2*A n) (1/A n) (W n) true ≤ 𝑰+1 := by
  have hn := Larch.norm_limit filter_width (shape hz)
  filter_upwards [hn.eventually (le_mem_nhds (half_lt_self phaseI_pos)),
    Larch.scale (shape hz),base] with n hl hs s
  obtain ⟨h,_,hu,ha⟩ := hs
  have h₁ := Gauge.half_energy h (Bough.trim s).pos.le ha true
  have h₂ := h₁.trans (Gauge.lead_rate h hu)
  have h₃ : 224*F n ≤ 1 := ((s.C 224).mul (Bough.trim s)).le s.unit
  refine ⟨hl,?_⟩
  rw [F] at h₃
  rw [Plume.share]
  linarith only [(abs_le.mp h₂).2,h₃,phaseI_pos]

end Canopy
end Moat
