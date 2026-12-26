module

public import Moat.TrayFront
public import Moat.TrayContract
public import Moat.FluxKernel
public import Moat.CompassSight

/-! # Uniform differentiated bounds for each orientation of the exchange numerator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

open Moat.Atlas
variable {ρ : Index L → Site L} {v : Index L}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))

open Moat.Shear Moat.PairLog
variable {α η e w r s : ℝ} {P k p q : Site L}
local notation "𝜂" => (e*α/10^9)

open Moat.Compass
variable {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
    {m : Site L → Site L → ℝ} {κ ν τ : Index L → Site L}
    {D₀ b₀ : ℝ}
local notation "𝕄" => Flux.collapse W Q

def SoftPair (d B : ℝ) (n : ℕ) (m : Site L → Site L → ℝ) :=
  ∀ κ ν : Index L → Site L, Path κ → Path ν →
    ∀ x, At d (Sq B) n (fun y => m (κ y) (ν y)) x

theorem negative_pair {f : Site L → ℝ} (h : Soft d 1 n f) :
    SoftPair d (4^n) n (fun k p => -(f k*f p)) := by
  intro κ ν hk hp x
  refine ((((h _ hk x).times (h _ hp x)).scale (-1)).sq_up ?_).congr ?_
  · simp
  exact fun y _ => by ring

def route (m : Site L → Site L → ℝ) (W : Site L → J × H → ℝ)
    (Q : J → H → Site L → ℝ) (κ ν τ : Index L → Site L) (y : Index L) :=
  Flux.rail m (Flux.collapse W Q) (κ y) (ν y) (τ y)

def railCost (n : ℕ) (b B C : ℝ) := 4^n*(b*(4^n*(B*C)))

theorem rail (hW : Coeff d B n W) (hQ : ∀ j, Coeff d C n (fun v h => Q j h v))
    (hm : SoftPair d b n m) (hc : 0 ≤ C)
    (hk : Path κ) (hp : Path ν) (hq : Path τ) (hr : Path (fun y => κ y+ν y)) (x : Index L) :
    At d (Ball (railCost n b B C)) n (route m W Q κ ν τ) x := by
  have he : At d (Rows C) n (fun y j h => Q j h (τ y)) x :=
    rows_of_ball (fun j => hQ j _ hq x)
  exact (hm _ _ hk hp x).factor ((hW _ hr x).dot he hc)

theorem route_live (hy : route m W Q κ ν τ y ≠ 0) :
    m (κ y) (ν y) ≠ 0 ∧ ∃ j h, W (κ y+ν y) (j,h) ≠ 0 ∧ Q j h (τ y) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change m (κ y) (ν y)*Flux.collapse W Q (κ y+ν y) (τ y) j ≠ 0 at hj
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj)
  exact ⟨left_ne_zero_of_mul hj,j,i,left_ne_zero_of_mul hi,right_ne_zero_of_mul hi⟩

end Tray
end Moat
