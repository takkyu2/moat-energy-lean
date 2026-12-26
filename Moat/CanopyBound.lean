module

public import Moat.CanopyCoarse
public import Moat.BoughTransport
public import Moat.PollenResult

/-! # The lattice trimer and its physical realization for the same box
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
variable {s : Base (B (X n)) (X n) (Y n)}
local notation "𝒚" => (Y n)
local notation "𝒘" => (W n)
local notation "𝒕" => (S n)
local notation "𝑬" => (𝒕^2*𝒘^3)
local notation "𝑳" => (P n)
local notation "𝒂" => (A n)
local notation "𝑽" => value β Z v d n
local notation "𝑱" => repair β Z v d n
local notation "𝑲" => Larch.trimer (L:=𝑳) (X n) 𝒂 𝒘 𝒕 v β Z d
local notation "𝑭" => Larch.pair (L:=𝑳) 𝒂 𝒘 𝒕
local notation "𝑵" => Plume.norm 𝑳 (2*𝒂) (1/𝒂) 𝒘
local notation "𝑶" => Plume.share 𝑳 (2*𝒂) (1/𝒂) 𝒘 true
local notation "𝑴" => Pollen.allowance C
local notation "𝑮" => (𝒕^4*𝒘/𝑰)
local notation "𝝂" => ((2560*𝑴+2+v)/𝒚*𝑬)

def rigidity := 128*(Pollen.rigidity+1)+1

theorem bound (m : Bough.Room s 𝑳 (R n) β Z)
    (hn : 𝑰/2 ≤ 𝑵) (ho : 𝑶 ≤ 𝑰+1)
    (hd : Offset.Tame C d) (hc : C ≤ 𝒚) (hM : 𝑴 ≤ 𝒚)
    (hi : 2/𝑰 ≤ 𝒚) (hv : 0 < v) (hu : v⁻¹ ≤ 𝒚)
    (ht : 𝑽 ≤ 𝒚^6*𝑬) (hp : 𝑱 ≤ 𝑬) :
    reduced (.finite v hv) (X n^1600) ≤ 𝑽 + 𝝂 ∧
    ∀ c : ℝ, 0 < c → v = 2*(9+c) →
      reduced .hard (X n^1600) ≤ 𝑽 + 𝝂 + rigidity/c*𝑬 := by
  have h₁ := ((s.C 2).mul s.width).le s.rms
  have h₂ := ((Bough.tone s).pow 2).le ((Bough.threshold s).pow 5)
  have h₃ := hc.trans (s.log_base.le (s.unit.div s.axis))
  have h₄ := (((s.C 2304).mul ((s.coeff _ hd.one hc).pow 4)).mul s.width).le s.unit
  obtain ⟨h₅,h₆,h₇,h₈⟩ := Pollen.bounds m.frame h₁ m.margin h₂ hd h₃ h₄ ho hn hp
  have h₉ : Duet.first 𝑭 ≤ 𝒚*𝒕^4/(𝒘*𝒂) := h₇.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi (by positivity))
      (mul_nonneg s.width.pos.le (Bough.threshold s).pos.le))
  exact m.transport (Pollen.support m.frame m.margin) (Larch.trimer_sym ..) h₅ hM h₆
    (Larch.even 𝒂 𝒘 𝒕) (Larch.normalized ((half_pos phaseI_pos).trans_le hn) _)
    h₉ hv hu ht h₈

end Canopy
end Moat
