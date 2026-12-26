module

public import Moat.CompassFold
public import Moat.EdgeSend
public import Moat.TariffPay

/-! # Angular control for the actual pair of reflected plateau lists
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P v : Site L} {o : Bool}
  {u a b c₀ t x y R α η σ r D e : ℝ}

open Moat.Patchwork
variable {J : Type} [Fintype J] {A C d w : ℝ} {W : Site L → J → ℝ}
    {F : Site L → Site L → J → ℝ} {Z : Finset (Site L)}

open Moat.Receiver Moat.Aperture
variable {U : Bool → J → Site L → ℝ} {Y : Finset (Site L)}
    {s B ε ρ : ℝ} {f μ : Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝑚" => EdgeMask.beam (2*α) d Y Z (disk L r)
local notation "𝑞" => Tariff.high (2*α) B w (disk L r) (disk L (r+16*s)) μ f

theorem plateau (hz : Plateau.Window s r ε Z)
    (hl : 𝑚 o q l ≠ 0) (hv : 𝑞 o q v ≠ 0) :
    jac o v ≤ jac o l+4*(r+16*s) := by
  have h₁ := (Plateau.front_live hz (Sill.live hl).2).2
  have h₂ := (Plateau.back_live (r:=r) (s:=s) (q:=q) (k:=v)
    (right_ne_zero_of_mul hv)).2
  linarith only [(perturb o (-q) v).1,(perturb o l q).1,h₁,h₂,
    Sill.jac_neg o q,gap_comm q l]

theorem reflected (hz : Plateau.Window s r ε Z)
    (h : Ends (2*α) (η/4) A U 𝑚)
    (hd : Data (2*α) (η/4) A C t (couple U 𝑚)) :
    Sheets α η t A (fold (lift (2*α) C (couple U 𝑚))) ∧
      Reads α η t (4*(r+16*s)) (fold (lift (2*α) C (couple U 𝑚))) (byAxis J 𝑞) := by
  exact ⟨folded (sheets hd),read_lift h hd
    (fun _ _ _ _ hl hv => plateau hz hl hv)⟩

end Compass
end Moat
