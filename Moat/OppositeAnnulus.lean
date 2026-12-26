module

public import Moat.AnnulusSeries
public import Moat.OppositeLevels
public import Moat.RecordPair

/-! # Paired annihilations with the total momentum confined to one annulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Localized Moat.Spectral Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {S T Z Y : Finset (Site L)} {M : Family L Unit Unit}
    {a b A : ℝ} {w z : Site L}


omit [NeZero L] in
theorem target_smooth (Z : Finset (Site L)) (d r : ℝ) (i j : Unit) :
    smear Z (target L d r) i j = lifted Z (lift d r) := by
  rw [lifted_smooth]
  rfl

theorem error_sym (ψ : Wave (Site L)) (M : Family L Unit Unit)
    (d r : ℝ) (Z : Finset (Site L)) :
    Spectral.Symmetric (error ψ M d r Z) := by
  intro k q
  simp only [error,bundle,Fintype.sum_unique,Pi.sub_apply,target_smooth,source]
  rw [lifted_sym Z _ k q,atom_comm _ _ k q,mul_comm (near d k)]

theorem full (hψ : State .hard N ψ) (T : Tag L) (d r : ℝ) (Z : Finset (Site L)) :
    rect (error ψ (fun x _ _ => T x) d r Z) univ univ = Record.P ψ T (near d) (near d) := by
  unfold error
  rw [rect_bundle_sub,rect_bundle,rect_bundle]
  simp only [Fintype.sum_unique,target_smooth,lifted_kill hψ.fits,sub_zero]
  rfl

def annulusCost (ψ : Wave (Site L)) (N j : ℕ) (d h : ℝ) :=
  seriesCost ψ N j (10^50*√(volume L)) (10^50*√(N/d)) h

theorem cost_eq (hd : 0 < d) (_hr : 0 < r) (h : ℝ)
    (ψ : Wave (Site L)) (N j : ℕ) :
    seriesCost ψ N j (10^50*√(volume L/r)) (10^50*√(N/(d*r))) h =
      annulusCost ψ N j d h / √r := by
  rw [seriesCost,annulusCost,seriesCost,←div_div,
    sqrt_div (volume_pos _).le,sqrt_div (by positivity : 0 ≤ (N:ℝ)/d)]
  ring

theorem annulus (hψ : State .hard N ψ) {T : Tag L} (hm : Solo T)
    (hf : Focus ψ (fun x _ _ => T x) r)
    (hd : radii d r) (hh : 0 < h) (hL : 1 ≤ h*L) (hR : 1 ≤ r*L)
    (hhd : d^4 ≤ h) (hhr : h ≤ d*r) (j : ℕ) (hj : 3 ≤ 4^j*h) :
    |Record.P ψ T (near d) (near d)| ≤ annulusCost ψ N j d h / √r := by
  have hr := hd.2.2.1
  have hx := hd.1
  have hv := volume_pos L
  have he : h ≤ d := hhr.trans (mul_le_of_le_one_right hx.le (by linarith [hd.small]))
  obtain ⟨Z,hz⟩ := slant_exists (L:=L) hx (by linarith [hd.2.1]) hh he
  have hc := total_charge hψ hm hf hd hh hL hR hhd hhr hz
  rw [←cost_eq hx hr,←full hψ T d r Z,←shell_full L hj]
  refine sum_charges (by positivity) (by positivity) hh hψ (error_sym ψ _ d r Z) ?_ j
  intro i
  rw [show rate (10^50*√(volume L/r)) (10^50*√((N:ℝ)/(d*r))) (4^i*h) i =
    unitCost L N i d r (4^i*h) by unfold rate unitCost;ring]
  exact hc i

end Opposite
end Moat
