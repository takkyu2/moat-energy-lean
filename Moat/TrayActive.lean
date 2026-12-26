module

public import Moat.TrayCycle
public import Moat.TrayRail
public import Moat.TrayPropagator

/-! # A differentiated nonzero row still lies over a transverse sheet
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

theorem sheet_near (hs : Sheets α η t B W)
    (hg : Compass.Grid L α η (t+4*n*step L) r σ) (hp : Path ρ)
    (hy : Reach n x y) (hw : W (ρ y) ≠ 0) :
    ∃ o k l, Arc α η σ o (ρ x) k l := by
  obtain ⟨o,k,l,⟨hk,hl,hg',hj,hc,hq⟩,_⟩ := hs _ hw
  have he := spread hp hy
  have ht := mul_nonneg (by positivity : 0 ≤ 4*(n:ℝ)) (step_pos L).le
  have hh : Compass.Pair α η (t+4*n*step L) o (ρ x) k l :=
    ⟨hk.trans (le_add_of_nonneg_right ht),hl.trans (le_add_of_nonneg_right ht),
      by linarith only [gap_tri (ρ x) (ρ y) (k+l),he,hg'],hj,hc,hq⟩
  obtain ⟨o',k',l',ha,_⟩ := exists_arc (hg.angle.trans_le (hh.correct hg).1)
  exact ⟨o',k',l',ha⟩

set_option maxHeartbeats 700000 in
theorem live (hs : Sheets α η t B W) (hg : Compass.Grid L α η (t+4*n*step L) r σ)
    (hl : ∀ j h q, Q j h q ≠ 0 → height q+4*n*step L ≤ w)
    (hq : Path τ) (hr : Path (fun y => κ y+ν y)) (hy : Reach n x y)
    (hu : route m W Q κ ν τ y ≠ 0) : supports α η σ w (κ x+ν x) (τ x) := by
  obtain ⟨_,j,h,hw,hv⟩ := route_live hu
  have hh : height (τ x) ≤ w := (shell_move hq hy).1.trans (hl j h (τ y) hv)
  have hp : W (κ y+ν y) ≠ 0 := fun he => hw (congrFun he (j,h))
  exact ⟨mem_shell.mpr hh,sheet_near (ρ:=fun z => κ z+ν z) hs hg hr hy hp⟩

theorem active_rail (hs : Sheets α η t D W) (hg : Compass.Grid L α η (t+4*n*step L) r σ)
    (hl : ∀ j h q, Q j h q ≠ 0 → height q+4*n*step L ≤ w)
    (hW : Coeff d B n W) (hQ : ∀ j, Coeff d C n (fun v h => Q j h v))
    (hm : SoftPair d b n m) (hc : 0 ≤ C)
    (hk : Path κ) (hp : Path ν) (hq : Path τ) (hr : Path (fun y => κ y+ν y)) (x : Index L) :
    At d (Ball (railCost n b B C * gate α η σ w (κ x+ν x) (τ x))) n
      (route m W Q κ ν τ) x := by
  rw [gate]
  split
  · rw [mul_one];exact rail hW hQ hm hc hk hp hq hr x
  next he =>
    rw [mul_zero]
    refine At.vanish (by simp [Ball]) ?_ d
    intro y hy
    by_contra hn
    exact he (live hs hg hl hq hr hy hn)

end Tray
end Moat
