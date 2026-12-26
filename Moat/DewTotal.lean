module

public import Moat.DewSum

/-! # Endpoint estimate with only scale and density inputs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dew
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


open Moat.Thicket
variable {μ G ρ K H x y z₀ ξ β ε : ℝ}
    {I : Type} [Fintype I] [Nonempty I]
local notation "𝑉" => volume L
local notation "𝒕" => selected r w τ
local notation "𝒄" => Ladder.count ψ h τ

theorem total (sc : Range L N j h r d w v α μ) (p : Thicket.Grid d α n)
    (hn : n ≤ j) (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N)
    (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B) (hk : (N:ℝ) ≤ K*a*𝑉) :
    ∑ i : Fin n, Thicket.cost I ρ a b B ψ N j h r d w (Fan.width d i) ≤
      10^165*factor I ρ b B K*(h*μ*𝑉) := by
  have hh := sc.pos
  have hv := volume_pos L
  have hμ := sc.mu
  have hf := zero_le_one.trans (one I ρ b B K)
  refine (sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ => point (I:=I) sc
    (by linarith only [p.pos,width_base p.pos (i : Fin n)] : d ≤ Fan.width d i)
    hρ ha hb hB hk ψ)).trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hl := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (show 0 ≤ r^2*√r by positivity)).trans sc.shift
  suffices h₀ : h*(∑ i : Fin n, amount ψ j h r d w μ (Fan.width d i)) +
      n*(r^2*√r*𝑉) ≤ 101*(h*μ*𝑉) by
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤
      10^162*factor I ρ b B K)).trans ?_
    linarith only [show 0 ≤ factor I ρ b B K*(h*μ*𝑉) by positivity]
  linarith only [mul_le_mul_of_nonneg_left (amount_sum sc p hn hψ he) hh.le,
    mul_le_mul_of_nonneg_right hl hv.le]

end Dew
end Moat
