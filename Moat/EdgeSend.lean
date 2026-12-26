module

public import Moat.EdgePair

/-! # The final remote mask and its smoothed packet
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace EdgeMask
open MeasureTheory Moat.Contour
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Cloud
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)

def arcPart (L : ℕ) [NeZero L] (α B w : ℝ) :=
  cut (shell L (B*w)) (remote α)

def beam (α d : ℝ) (Y Z W : Finset (Site L)) :=
  Sill.send α Z W (expand Y d (remote α))

theorem beam_cut (hy : Pane.Frame (d/16) Y) (hb : B*w ≤ d/4) (α : ℝ) :
    cut (shell L (B*w)) (expand Y d (remote α)) = arcPart L α B w :=
  expand_cut hy hb _

theorem beam_live (hα : 0 < α) {j : Site L} (hk : beam α d Y Z W o j k ≠ 0) :
    ∀ b, α ≤ jac b k :=
  remote_live hα (left_ne_zero_of_mul (Sill.live hk).1)

theorem beam_inside (hy : Pane.Frame (d/16) Y) (α : ℝ) (Z W : Finset (Site L)) (o : Bool) :
    Receiver.inside d (beam α d Y Z W o) :=
  fun _ _ hk => by rw [beam,Sill.send,expand_zero hy _ hk,mul_zero,zero_mul]

theorem beam_packet (hy : Pane.Frame (d/16) Y) (hz : Plateau.Window s r ε Z)
    (hα : 0 < α) (hα' : α ≤ 1) (ha : d ≤ α) (hd : d ≤ s)
    (hr : 2*(r+16*s) ≤ R) (o : Bool) :
    Patchwork.Packet d R (Sill.amp expense 𝒴) (2*(𝒴).card) (Sill.envelope expense)
      (beam α d Y Z 𝒴 o) :=
  Sill.send_packet hz hα hα' (by linarith only [hy.1]) hd hr
    (expand_unit Y d (remote_unit α)) expense_pos
    (expand_regular hy (remote_smooth (by linarith only [hy.1]) ha)) o

theorem beam_sq (hz : Plateau.Window s r ε Z) (hα : 0 < α) (he : 0 ≤ ε)
    (hh : 2*(r+16*s) ≤ ε*α) (Y : Finset (Site L)) (d : ℝ) (o : Bool) (k : Site L) :
    ∑ j, (beam α d Y Z 𝒴 o j k)^2 ≤ (1+ε)*π*jac o k :=
  Sill.send_sq hz hα he hh (expand_unit Y d (remote_unit α))
    (fun _ hk => remote_live hα (left_ne_zero_of_mul hk)) o k

theorem radial_bound (hα : 0 < α) (hB : B*w < R)
    (hβ : B*w ≤ b) (L : ℕ) [NeZero L] (k : Site L)
    (hk : Tariff.band k * arcPart L α B w k ≠ 0) :
    height k < R ∧ |Tariff.band k * arcPart L α B w k| ≤ height k ∧ height k^2 ≤ b^2 := by
  have h : Tariff.Supported α B w (arcPart L α B w) := supported L hα B w
  have ht := (h.2 k (right_ne_zero_of_mul hk)).2
  rw [abs_mul,abs_of_nonneg (h.1 k).1]
  exact ⟨ht.trans_lt hB,mul_le_of_le_one_right (abs_nonneg _) (h.1 k).2,
    pow_le_pow_left₀ (height_nonneg k) (ht.trans hβ) _⟩

theorem joint {K : Type} [Fintype K] {u : Bool → K → Site L → ℝ}
    (hy : Pane.Frame (d/16) Y) (hz : Plateau.Window s r ε Z)
    (hα : 0 < α) (he : 0 ≤ ε) (hs : 2*(r+16*s) ≤ ε*α)
    (ht : 0 < t) (ht' : 2*t ≤ α/4) (ht₀ : 2*t ≤ η/2) (hd : d ≤ η/2) (he' : η ≤ 1/2)
    (hu : ∀ o j k, u o j k ≠ 0 → expand Y d (tip t o) k ≠ 0)
    (hv : ∀ o k, ∑ j, u o j k ^ 2 ≤ 1) :
    Patchwork.Ends α η (1+ε) u (beam α d Y Z 𝒴) :=
  ⟨hα,he',fun _ _ _ h => axial hy ht ht' ht₀ hd he' (hu _ _ _ h),
    fun _ _ _ h => beam_live hα h,hv,beam_sq hz hα he hs Y d⟩

end EdgeMask
end Moat
