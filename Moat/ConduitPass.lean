module

public import Moat.ConduitShift

/-! # A single plateau after returning the two lists in their separate colors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

variable {x z a h E M P G : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {I K H : Type} [Fintype I] [Nonempty I] [Fintype K] [Fintype H]
    {T U : Bool → Mirror.Test I L} {V : Site L → Bool × K → Op I (Site L)}
    {σ f g : Site L → ℝ} {S : Bool → Site L → ℝ}
open Moat.Dual Moat.Axial Moat.Localized
variable {Z Y W : Finset (Site L)} {θ u w s a₀ : ℝ} {χ μ : Site L → ℝ}
    {P : Bool → K → Site L → ℝ} {V' : Site L → Bool × K → Op I (Site L)}
    {M M' : Site L → Bool × Label L → Op I (Site L)}


def center (k : Label L) := k.1
def smear (χ : Site L → ℝ) (T : Bool → Mirror.Test I L) (o : Bool) :=
  Sieve.filterTest χ (T o)

omit [Nonempty I] in
theorem give_add (r : ℝ) (i : I) (P : Bool → K → Site L → ℝ)
    (V V' : Site L → Bool × K → Op I (Site L)) :
    Sill.give r i P (V+V') = Sill.give r i P V + Sill.give r i P V' := by
  funext o y
  apply LinearMap.ext
  intro v
  simp only [Sill.give,LinearMap.sum_apply,LinearMap.comp_apply,Pi.add_apply,
    LinearMap.add_apply,map_add,sum_add_distrib]

omit [Nonempty I] in
theorem whole_add (r : ℝ) (i j : I) (Z : Finset (Site L)) (θ t u : ℝ)
    (M M' : Site L → Bool × Label L → Op I (Site L)) :
    Beacon.whole r i j Z θ t u (M+M') =
    Beacon.whole r i j Z θ t u M + Beacon.whole r i j Z θ t u M' := by
  simp only [Beacon.whole,Beacon.mainTest,give_add]
  abel

theorem plateau_sum (hz : Pane.Frame a Z) (hw : (∀ k, gap k 0 ≤ 2*D → χ k = 1))
    (hh : 2*b+28*a ≤ D) (hk : gap (k+q) 0 ≤ b)
    {j : Label L} (hp : Axial.pair Z j p ≠ 0) :
    χ (k+q+p-center j) = 1 := by
  have hl := Axial.live hz (left_ne_zero_of_mul hp)
  have he := gap_shift (k+q) 0 p
  have hf := gap_shift (k+q+p) j.1 (-j.1)
  rw [zero_add] at he
  rw [add_neg_cancel,←sub_eq_add_neg] at hf
  refine hw _ (hf.trans ?_)
  linarith only [gap_tri (k+q+p) p j.1,he,hl,hh,hk,hz.1]

theorem returned (hr : 1 < r) (hz : Pane.Frame a Z) (hw : (∀ k, gap k 0 ≤ 2*D → χ k = 1))
    (hb : 0 ≤ b) (hh : 2*b+28*a ≤ D) (hk : gap (k+q) 0 ≤ b)
    (i j : I) (θ t u : ℝ) (M : Site L → Bool × Label L → Op I (Site L))
    (o : Bool) (ψ : Wave (Site L)) :
    Spectral.atom ψ (tag r (Beacon.whole r i j Z θ t u (modulate χ center M) o)) k q =
    Spectral.atom ψ (tag r (smear χ (Beacon.whole r i j Z θ t u M) o)) k q := by
  have ha := hz.1
  have hχ : χ (k+q) = 1 := hw _ (by linarith only [hk,hb,ha,hh])
  simp only [smear,Sieve.filter_tag,Sieve.atom,hχ,one_mul,Beacon.whole,Pi.add_apply,
    Sill.atom_add,Beacon.mainTest]
  exact congrArg₂ (· + ·)
    (preserve_atom hr i center M o ψ k q (fun _ _ hp =>
      plateau_sum hz hw hh hk (right_ne_zero_of_mul hp)))
    (preserve_atom hr j center M o ψ k q (fun _ _ hp =>
      plateau_sum hz hw hh hk (right_ne_zero_of_mul hp)))

end Conduit
end Moat
