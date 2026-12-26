module

public import Moat.SapTests

/-! # Label dependent modulation preserves the sum of the two measurements
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sap
open Moat.Chords Moat.Spectral Moat.Axial Moat.Mirror Moat.Receiver Moat.Pane
open Moat.Escort Moat.Conduit
variable {L : ℕ} [NeZero L] {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K]
    {r a b D α β d s v w : ℝ} {ψ : Wave (Site L)} {k q : Site L} {o : Bool}
    {i j l i₀ i₁ : I} {Z W : Finset (Site L)}
    {P : Bool × K → Site L → ℝ} {F : Bool → K → Site L → ℝ}
    {V V' : Site L → Bool × K → Op I (Site L)}
    {σ χ f g m : Site L → ℝ} {U : J → Site L → ℝ}

variable {H : Bool → Site L → ℝ}
    {M M' : Site L → Bool × Label L → Op I (Site L)}
    {θ t : ℝ} {X Y Z₀ : Finset (Site L)} {n : ℕ}
local notation "𝑷" => clip Z θ t
local notation "𝑭" => (fun o => Axial.list Z (H o))
local notation "𝑻" => total r i₀ i₁ 𝑷 𝑭 χ M M'
local notation "𝑼" => Sill.give r i₀ (groups 𝑷) M
local notation "𝑹" => rest r i₀ i₁ 𝑷 𝑭 χ M M'
local notation "𝑽" => (M+modulate χ center M')
local notation "𝜎" => Vane.window X n Z₀ Y W

theorem returned (hr : 1 < r) (hz : Frame a Z)
    (hw : ∀ k, gap k 0 ≤ 2*D → χ k = 1) (hb : 0 ≤ b) (hh : 2*b+28*a ≤ D)
    (hk : gap (k+q) 0 ≤ b) (i j : I) (θ t : ℝ) (H : Bool → Site L → ℝ)
    (M : Site L → Bool × Label L → Op I (Site L)) (o : Bool) (ψ : Wave (Site L)) :
    Spectral.atom ψ (tag r (full r i j (clip Z θ t) (fun u => Axial.list Z (H u))
      (modulate χ center M) o)) k q =
    Spectral.atom ψ (tag r (smear χ (full r i j (clip Z θ t) (fun u => Axial.list Z (H u)) M) o)) k q := by
  have ha := hz.1
  have hχ : χ (k+q) = 1 := hw _ (by linarith only [hk,hb,ha,hh])
  simp only [Conduit.smear,Sieve.filter_tag,Sieve.atom,hχ,one_mul,full,Pi.add_apply,Sill.atom_add]
  exact congrArg₂ (· + ·)
    (preserve_atom hr i center M o ψ k q (fun _ _ hp =>
      plateau_sum hz hw hh hk (right_ne_zero_of_mul hp)))
    (preserve_atom hr j center M o ψ k q (fun _ _ hp =>
      plateau_sum hz hw hh hk (right_ne_zero_of_mul hp)))

theorem coincide (hr : 1 < r) (hz : Frame a Z)
    (hw : ∀ k, gap k 0 ≤ 2*D → χ k = 1) (hb : 0 ≤ b) (hh : 2*b+28*a ≤ D)
    (hk : gap (k+q) 0 ≤ b) :
    Spectral.atom ψ (tag r (full r i₀ i₁ 𝑷 𝑭 𝑽 o)) k q =
      Spectral.atom ψ (tag r (𝑻 o)) k q := by
  have ha : full r i₀ i₁ 𝑷 𝑭 𝑽 =
      full r i₀ i₁ 𝑷 𝑭 M + full r i₀ i₁ 𝑷 𝑭 (modulate χ center M') := by
    simp only [full,give_add];abel
  rw [ha,total,rest,←add_assoc]
  simp only [Pi.add_apply,Sill.atom_add,Sap.returned hr hz hw hb hh hk]
  rw [full,Pi.add_apply,Sill.atom_add]

end Sap
end Moat
