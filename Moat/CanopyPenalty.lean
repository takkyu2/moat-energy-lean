module

public import Moat.CanopyBound

/-! # Uniform physical upper inequalities at any fixed contact penalty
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
def aim (k n : ℝ) := S n^4*W n/𝑰 + k*(S n^2*W n^3)

theorem penalties (hv : 0 < v) (hε : 0 < ε) :
    ∀ᶠ n in 𝓵,
      reduced (.finite v hv) n ≤ aim (Larch.ideal v+ε) n ∧
      ∀ c : ℝ, 0 < c → v = 2*(9+c) →
        reduced .hard n ≤ aim (Larch.ideal v+ε+rigidity/c) n := by
  obtain ⟨β,Z,hz⟩ := LogShell.choose_constants (L:=256) le_rfl
  let δ := min 1 (ε/2)
  have hδ : 0 < δ := lt_min one_pos (half_pos hε)
  obtain ⟨d,hd,h₁⟩ := input hz hv hδ
  obtain ⟨C,hC⟩ := Offset.tame hd
  have ht : Tendsto (fun n => (2560*Pollen.allowance C+2+v)/Y n) 𝓵 (𝓝 0) :=
    tendsto_const_nhds.div_atTop infinity
  filter_upwards [frames hz clock,norms hz,h₁,Dilute.small,
    infinity.eventually (eventually_ge_atTop C),
    infinity.eventually (eventually_ge_atTop (Pollen.allowance C)),
    infinity.eventually (eventually_ge_atTop (2/𝑰)),
    infinity.eventually (eventually_ge_atTop v⁻¹),
    infinity.eventually (eventually_ge_atTop (Larch.ideal v+δ)),
    ht.eventually (ge_mem_nhds (half_pos hε))]
    with n hf hn he hs hc hm hi hu hk ha
  obtain ⟨s,m⟩ := hf
  have hE : 0 ≤ S n^2*W n^3 := (Bough.core s).pos.le
  have hp := he.2.trans (mul_le_of_le_one_left hE (min_le_left ..))
  obtain ⟨h₂,h₃⟩ := bound m hn.1 hn.2 hC hc hm hi hv hu (coarse m hi hk he.1) hp
  rw [root hs.1] at h₂ h₃
  have he' := (add_le_add he.1 (mul_le_mul_of_nonneg_right ha hE)).trans
    (show _ ≤ aim (Larch.ideal v+ε) n by
      unfold aim
      rw [add_assoc,← add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by linarith only [show δ ≤ ε/2 from min_le_right ..]) hE))
  refine ⟨h₂.trans he',fun c hh hv' => (h₃ c hh hv').trans
    ((add_le_add he' le_rfl).trans_eq ?_)⟩
  unfold aim
  rw [add_assoc,←add_mul]

end Canopy
end Moat
