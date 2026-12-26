module

public import Moat.BoughDirect
public import Moat.BoughRamp
public import Moat.QuartetTrial

/-! # Canonical trial with only scalar allowances for the physical correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bough
open Ruler LogShell
variable {N L R : ℕ} {x y β Z M : ℝ} {s : Ruler.Base N x y}
local notation "𝒘" => (x^800/y)
local notation "𝒕" => ((1+x)*x^800)
local notation "𝒏" => (x^1600)
local notation "𝒂" => (1/y^10)
local notation "𝑯" => (𝒘*y^40)
local notation "𝝆" => (𝒘*y^70)
local notation "𝒉" => (𝒘*y^500)
local notation "𝑫" => (1/y^60)
local notation "𝑪" => (y^20)
local notation "𝜺" => (1/y^4)
local notation "𝜼" => (1/y)
local notation "𝒖" => (x^20)
local notation "𝒓" => (LogShell.ratio y)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑮" => (𝒕^4*𝒘)
set_option exponentiation.threshold 5000
set_option maxHeartbeats 800000
variable {D G H J v k : ℝ}
local notation "𝑨" => (x^1190)
local notation "𝑶" => (Duet.overhead L 𝑨)
local notation "𝑸" => (x^1999)
local notation "𝒆" => (x^2006)
local notation "𝑰" => Contour.phaseI
open Mosaic.Ramp

variable [NeZero L] {T : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑺" => Duet.tip L
local notation "𝑴" => TripleSquare.weight 𝑺 (Tiles.mass 𝒘) T
local notation "𝑭" => Duet.first (Duet.residual 𝒕 f T)
local notation "𝑷" => Duet.expense 𝑺 f T
local notation "𝑯₀" => Duet.expense 𝑺 (Duet.push f) (Duet.lift 𝑺 T)
namespace Room
variable (m : Room s L R β Z)
include m

theorem trial (ht : Pollen.active 𝑺 𝒂 T) (hf : Duet.Full 𝑺 T)
    (hm : 𝑴 ≤ M*𝑬) (hy : M ≤ y)
    (hn : Duet.second T ≤ 6*M/𝒂*(𝒕^2*𝒘)) (hk : Duet.expense 𝑺 f T ≤ y^6*𝑬)
    (he : ∀ p, f (-p) = f p) (hw : ∑ p, f p = 𝒕^2)
    (hp : Duet.first f ≤ y*𝒕^4/(𝒘*𝒂))
    (hd : 𝑭 + 𝑬/y ≤ D^2) (hd' : 0 ≤ D)
    (hg : 𝑷 + 𝑴 + (2560*M+1)/y*𝑬 ≤ G^2) (hg' : 0 ≤ G)
    (hh : 𝑯₀ + 𝑬/y ≤ H^2) (hh' : 0 ≤ H) :
    (∀ v : ℝ, 0 < v → 𝒏 + Duet.loss R L 𝒕 𝑨 D ≤ (𝒕-4*(𝑶*𝑨))^2 →
      reduced .hard 𝒏 ≤ Duet.cost R L 𝑨 G + Mosaic.Ramp.bend R (𝑶*𝑨) (𝑶*H)/v +
        (9+v)*Duet.loss R L 𝒕 𝑨 D) ∧
    (∀ U : ℝ, ∀ hU : 0 < U, 𝒏 ≤ (𝒕-4*(𝑶*𝑨))^2 →
      reduced (.finite U hU) 𝒏 ≤ Duet.cost R L 𝑨 G + U/2*Duet.loss R L 𝒕 𝑨 D) := by
  obtain ⟨A,hA,hu⟩ := m.direct ht hf hm hy hn hk
  refine Quartet.trial m.ramp_pos m.block (Duet.axis m.box) he hf hA hw
    (tone s).pos.le ?_ (s.axis.pow 1190).pos.le ?_ hd' ?_ hg' ?_ hh'
    s.density.pos (s.density.lt s.unit) m.small_norm
  · exact fun p => (add_le_add le_rfl (hu p).1).trans (level s hp (portion s hn hy))
  · intro p
    obtain ⟨h₁,_,_,h₄⟩ := hu p
    have hd₁ := (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp h₁
    rw [mul_comm _ (6:ℝ)] at hd₁
    rw [add_assoc]
    exact (add_le_add le_rfl ((add_le_add
      (div_le_div_of_nonneg_right h₄ (by norm_num))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ (by positivity))
        (by norm_num))).trans (traces s))).trans hd
  · intro p
    rw [add_assoc] at hg
    exact (add_le_add le_rfl (hu p).2.1).trans hg
  exact fun p => (add_le_add le_rfl (hu p).2.2.1).trans hh

end Room

end Bough
end Moat
