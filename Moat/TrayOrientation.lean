module

public import Moat.TrayActive

/-! # From a live stencil to a bound in the fixed-total-momentum norm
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

def offset (n : ℕ) (b B C α σ w : ℝ) :=
  premium n * railCost n b B C * (8*w*rate α σ w)

def block (σ : ℝ) (m : Site L → Site L → ℝ) (W : Site L → J × H → ℝ)
    (Q : J → H → Site L → ℝ) (κ ν τ : Index L → Site L) :=
  toSymbol (transfer σ (route m W Q κ ν τ))

theorem on_route
    (hc : ∀ k p q j h, m k p ≠ 0 → W (k+p) (j,h) ≠ 0 → Q j h q ≠ 0 →
      σ^2 ≤ PairLog.sumSq k p q)
    (hrot : ∀ x, PairLog.sumSq (κ x) (ν x) (τ x) = 𝒮 x) :
    Cut σ (route m W Q κ ν τ) := by
  intro x hx
  obtain ⟨hh,j,h,hw,hq⟩ := route_live hx
  exact (hc _ _ _ _ _ hh hw hq).trans_eq (hrot x)

theorem convert {M : Index L → J → ℝ}
    (hd : 0 < d) (hs : step L ≤ d) (hσ : step L/d ≤ σ)
    (ht : 32*n*step L ≤ σ) (hc : Cut σ M) (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ x, At d (Ball (railCost n b B C * gate α η σ w (κ x+ν x) (τ x))) n M x)
    (hrot : ∀ x, PairLog.sumSq (κ x) (ν x) (τ x) = 𝒮 x)
    (hq : ∀ z, ∑ p, ∑ q, amount α η σ w (κ (z,p,q)) (ν (z,p,q)) (τ (z,p,q)) ≤
      8*w*rate α σ w*𝑉^2) :
    Regular d (offset n b B C α σ w) n (toSymbol (transfer σ M)) := by
  have hv := volume_pos L
  have hp := premium_pos n
  have hr : 0 ≤ railCost n b B C := by unfold railCost;positivity
  refine regular (U:=fun x => premium n * railCost n b B C/𝑉^2 *
    amount α η σ w (κ x) (ν x) (τ x)) ?_ ?_
  · intro x
    refine (propagate hd hs hσ ht hc (h x)).ball_up (le_of_eq ?_)
    unfold amount PairLog.propagator
    rw [hrot x]
    ring
  intro z
  simp only [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (hq z)
    (by positivity : 0 ≤ premium n * railCost n b B C/𝑉^2)).trans_eq
      (by unfold offset;field_simp)

end Tray
end Moat
