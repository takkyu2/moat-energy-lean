module

public import Moat.BrambleModel

/-! # The sharp grid contact cost of the model carrier
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y
local notation "𝑯" => (w/n*𝑉)
variable {α B x : ℝ}
open Moat.Flax Moat.Gauge Moat.Ribbon
set_option maxHeartbeats 720000
theorem price (hp : α ≤ p^6) (hb : 1/p ≤ B) (hw : 0 < w) (hn : 0 < n)
    (hs : Active θ w Y) (hw' : w ≤ 1/4) (ht : θ ≤ 1/8) (hm : 𝑴 ≤ (1+ε)*(n*𝑉)) :
    Lime.bill (fun _ _ => 1) 𝑹 ≤ (1+ε)*table L α B w / 8 * 𝑯 := by
  have hv := volume_pos L
  have hh := sum_le_sum (s:=univ) fun v _ => portion hp hb hw hn hs hw' ht v
  simp_rw [Flax.row] at hh
  rw [←mul_sum,sum_comm (f:=fun v o => zed α B w (turn o v)^2 *
    ∑ ζ, ‖fourier (Y o) ζ‖^2)] at hh
  simp only [←sum_mul,full α B hw,←mul_sum] at hh
  have he : 0 ≤ table L α B w * (w*𝑉) := by
    rw [←full α B hw false]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have h := hh.trans (mul_le_mul_of_nonneg_left hm he)
  rw [←le_div_iff₀' (by positivity)] at h
  simp only [Lime.bill,one_mul]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/𝑉)).trans_eq (by field_simp;ring)

end Bramble
end Moat
