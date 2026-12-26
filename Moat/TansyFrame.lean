module

public import Moat.BriarResult
public import Moat.HollyResult
public import Moat.OrbitSquares

/-! # Smoothing the axial synthesis vector in the momentum variable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)


def vector (Z : Finset (Site L)) (o : Bool) (p : Site L) (j : Bool × Label L) :=
  if j.1 = o then pair Z j.2 p else 0

theorem squared (h : Frame r Z) (o : Bool) (p : Site L) :
    ∑ j, (vector Z o p j)^2 = 1 := by
  rw [Fintype.sum_prod_type]
  cases o <;> simp [vector,double_sum h]

theorem smooth (h : Frame r Z) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d)
    (hh : 64 ≤ d*(u*L)) (o : Bool) (n : ℕ) :
    Coeff d 1 n (run (Cloud.part L u) (vector Z o) n) :=
  fun _ hp x => regular_run hu hu' hd hh (fun k => (squared h o k).le) hp n x

def constant := 8*((1024:ℝ)^2*Axial.cost^2)

theorem motion (h : Frame r Z) (hk : gap k 0 ≤ t) (o : Bool) (p : Site L) :
    ∑ j, (vector Z o p j-vector Z o (p+k) j)^2 ≤ constant*(t/r)^2 := by
  have he := (double_cost h h.1 le_rfl le_rfl).shift_sq hk p
  rw [Fintype.sum_prod_type (α₁:=Bool)]
  cases o <;> simpa [vector,Fintype.sum_bool,constant] using he

theorem close (h : Frame r Z) (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u)
    (o : Bool) (p : Site L) (n : ℕ) :
    ∑ j, (run X (vector Z o) n p j-vector Z o p j)^2 ≤ constant*((2*(n:ℝ)*u)/r)^2 := by
  have hp := probability hx n
  have he (j) : run X (vector Z o) n p j-vector Z o p j =
      ∑ v, (vector Z o (p+v) j-vector Z o p j)*distribution X n v := by
    rw [Tray.expand]
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hp,mul_one]
    exact congrArg (·-vector Z o p j) (sum_congr rfl fun v _ => mul_comm _ _)
  simp_rw [he]
  refine (sum_le_sum fun j _ => Orbit.jensen (nonnegative X n) hp.le
    (fun v => vector Z o (p+v) j-vector Z o p j)).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (le_of_eq (show (∑ v, constant*((2*(n:ℝ)*u)/r)^2*distribution X n v) = _
    from by rw [←mul_sum,hp,mul_one]))
  refine sum_le_sum fun v _ => ?_
  rw [←sum_mul]
  by_cases hv : distribution X n v = 0
  · rw [hv,mul_zero,mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (nonnegative ..)
  refine le_trans (le_of_eq ?_) (motion h (Tray.width hu hv) o p)
  exact sum_congr rfl fun _ _ => by ring

end Tansy
end Moat
