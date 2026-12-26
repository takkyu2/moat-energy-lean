module

public import Moat.AxialFrame

/-! # The tip packet and its exact sharp radial cut
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

abbrev Label (L : ℕ) := Site L × Site L

def list (Z : Finset (Site L)) (f : Site L → ℝ) (p : Label L) (k : Site L) :=
  f k*pair Z p k

def mask (Z Y : Finset (Site L)) (θ d : ℝ) (o : Bool) :=
  list Z (expand Y d (tip θ o))

def clip (Z : Finset (Site L)) (θ t : ℝ) (p : Bool × Label L) :=
  list Z (cut (shell L t) (tip θ p.1)) p.2

def amp (Z : Finset (Site L)) := 1024*expense*(1024*scale Z*scale Z)
def count (Z : Finset (Site L)) := load Z ^ 2
def price : ℝ := (1024*expense)^2*(1024^2*cost^2)

theorem grid (h : Frame r Z) (hy : Frame (d/16) Y)
    (hd : d ≤ θ) (hr : d ≤ r) (hR : 14*r ≤ R) (o : Bool) :
    Patchwork.Packet d R (amp Z) (count Z) price (mask Z Y θ d o) := by
  have hp : 0 < d := by linarith only [hy.1]
  exact Plateau.multiply (G:=fun _ => expand Y d (tip θ o))
    (double_cost h hp hr hR) expense_pos
    (fun _ k => (expand_unit Y d (tip_unit θ o) k).1)
    (fun _ => expand_regular hy ((tip_smooth hp hd o).enlarge hp (by norm_num))) le_rfl

theorem list_sq (h : Frame r Z) (f : Site L → ℝ) (k : Site L) :
    ∑ j, list Z f j k ^ 2 = f k ^ 2 := by
  simp only [list,mul_pow,←mul_sum,double_sum h,mul_one]

theorem first_sq (h : Frame r Z) (Y : Finset (Site L)) (θ d : ℝ) (o : Bool) (k : Site L) :
    ∑ j, mask Z Y θ d o j k ^ 2 ≤ 1 := by
  have he := expand_unit Y d (tip_unit θ o) k
  rw [mask,list_sq h]
  exact (Screen.unit_sq he.1 he.2).trans he.2

theorem inside (hy : Frame (d/16) Y) (Z : Finset (Site L)) (θ : ℝ) (o : Bool) :
    Receiver.inside d (mask Z Y θ d o) :=
  fun _ _ hk => by rw [mask,list,expand_zero hy _ hk,zero_mul]

theorem restrict_eq (hy : Frame (d/16) Y) (ht : t ≤ d/4)
    (Z : Finset (Site L)) (θ : ℝ) :
    Cutback.restrict t (mask Z Y θ d) = Receiver.groups (clip Z θ t) := by
  funext o j k
  rw [Cutback.restrict,Receiver.groups,clip,←expand_cut hy ht (tip θ o),mask,list,cut,cut]
  split <;> simp [list]

end Axial
end Moat
