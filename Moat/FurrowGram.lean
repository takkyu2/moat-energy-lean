module

public import Moat.FurrowAxial
public import Moat.BeaconGive

/-! # Commutator area for the full annular extension
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Furrow

open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.EdgeMask Moat.Vane Moat.Quill
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
    {α θ T β ε b t D d u s A : ℝ} {f m : Site L → ℝ} {n : ℕ}
    {k q : Site L} {o : Bool} {z : Size}
local notation "𝚫" => (2*(n:ℝ)*u)

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror Moat.Dual Moat.LocalTest Moat.Pane
variable {I J : Type} [Fintype I] [Fintype J]
    {Q : Bool → J → Site L → ℝ} {v r : ℝ}

theorem rows (hs : Mesh L z) (h : Frame v W) (hu : 0 < u) (hu' : u ≤ 1/100)
    (hur : u ≤ 14*v) (hu₀ : 3*z.σ ≤ u) (hl : 1 ≤ u*L) (o : Bool) (y : Site L) :
    RowBound (packets (probe W z o) y) (Beacon.rowCost * (v*u)) := by
  have hp := double_cost h h.1 le_rfl le_rfl
  let X := 1024*Axial.scale W*Axial.scale W
  have hx : 0 < X := hp.amplitude
  have he (j : Label L) (k : Site L) :
      |probe W z o j k| ≤ |pair W j k| := by
    rw [probe,Axial.list,abs_mul]
    have hv := annulus_unit hs o k
    rw [abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2
  apply packet_rows
  intro i
  obtain ⟨w,hw⟩ := hp.localize i
  refine (bounded_sum _ (S:=Aperture.window w (14*v) u)
    (a:=1024^2*Axial.cost^2) ?_ ?_).trans ?_
  · intro k hk
    by_cases hm : k ∈ shell L u
    · have hn : pair W i k = 0 := not_ne_iff.mp fun e => hk (mem_filter.mpr ⟨hm,hw k e⟩)
      simp [probe,Axial.list,hn]
    have hn : annulus L z o k = 0 := not_ne_iff.mp fun he =>
      hm (mem_shell.mpr ((annulus_live hs he).2.trans hu₀))
    simp [probe,Axial.list,hn]
  · intro k
    have hj : ∀ j, |pair W j k| ≤ X := fun j => (hp.regular j).size k trivial
    refine (mul_le_mul ((he i k).trans (hj i)) ((sum_le_sum fun j _ => he j k).trans
      ((hp.thin k).linear hx.le hj)) (sum_nonneg fun _ _ => abs_nonneg _) hx.le).trans ?_
    exact (le_of_eq (by ring : X*(Axial.load W^2*X) = Axial.load W^2*X^2)).trans hp.cost
  · refine (mul_le_mul_of_nonneg_left (Aperture.window_count w hu hu' hur hl)
      (by positivity : 0 ≤ 1024^2*Axial.cost^2)).trans_eq ?_
    unfold Beacon.rowCost
    ring


theorem protection (r β s : ℝ) (W : Finset (Site L)) (z : Size) (i j : I)
    (Q : Bool → J → Site L → ℝ) (y : Site L) (o : Bool) :
    Guard.Included (scaled β (port r i (probe W z o) y))
      (extra r i j s (shield W z β) (bothAxes Q) y) := by
  rw [Beacon.port_smul]
  have he : (fun k q => β*probe W z o k q) = groups (shield W z β) o := by
    funext k q
    simp only [groups,parts,shield,probe,Axial.list,mul_assoc]
  rw [he]
  intro x
  refine le_trans ?_ (Guard.left _ _ x)
  conv_rhs => rw [localMass,Fintype.sum_prod_type]
  exact single_le_sum (f:=fun b => ∑ k, ‖lower (port r i (shield W z β) y (b,k)) x‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ o)

end Furrow
end Moat
