module

public import Moat.PeonyResult
public import Moat.PeonySize

/-! # Signed trimer response tested against a single recoil channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Poppy
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ α B σ : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E} {z : Quill.Size}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑾" => Cress.weight p w
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y


open Moat.Hyssop Moat.Tulip
variable {φ : Momentum → ℝ} {C x : ℝ} {j q : Site L} {i : Bool}
local notation "𝑰" => Hyssop.ideal w n φ Y
local notation "𝒅" => Hyssop.weight w φ
local notation "𝒑" => PairLog.propagator σ
set_option maxHeartbeats 500000

open Moat.Offset Moat.Drift Moat.Balsa Moat.Tiles
local notation "𝑺" => Duet.tip L
local notation "𝑹₀" => spin L o (Hyssop.sign o ζ)
local notation "𝑫" => Offset.endpoint w φ
local notation "𝒖" => other v j
set_option exponentiation.threshold 5000

local notation "𝑨" => (Cove.denom w j v)
local notation "𝒔" => (Sage.slide C ε x)
local notation "𝑯" => Scale x L (p^6) (1/p) w


variable {u : Site L} {β : Transfer.Point → ℝ}
    {G H : Site L → Site L → Site L → E}
local notation "𝑩" => β (Dill.point w j v)
local notation "𝑮" => Cumin.ideal w β o (Y o)
local notation "𝝇" => Hyssop.sign o ζ
local notation "𝑲" => Site L
local notation "𝓑" => (Dill.sample w β o (Hyssop.sign o ζ))
set_option maxHeartbeats 1000000

def cost (σ : ℝ) (G H : 𝑲 → 𝑲 → 𝑲 → E) :=
  PairLog.total (fun k u v =>
    (‖G k u v‖^2+2*(⟪G k u v,H k u v⟫_ℂ).re)*PairLog.propagator σ k u v)

def base (w : ℝ) (φ : Momentum → ℝ) (o : Bool) (ζ k u v : 𝑲) :=
  Wren.target w o u + Wren.target w o v + Hyssop.weight w φ (ζ-k) ζ o

def atLeg (σ w : ℝ) (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) (o : Bool) (ζ k u : 𝑲) :=
  let v := ζ-k-u
  Peony.change (Wren.target w o u) (Wren.target w o v) (Hyssop.weight w φ (ζ-k) ζ o)
    (Dill.sample w β o (Hyssop.sign o ζ) (k-ζ) u) * PairLog.propagator σ k u v

def correction (σ w : ℝ) (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) (o : Bool) (ζ : 𝑲) :=
  (∑ k, ∑ u, atLeg σ w φ β o ζ k u)/(w*Moat.volume L^2)

def aligned (G H : 𝑲 → 𝑲 → 𝑲 → E) (w : ℝ) (φ : Momentum → ℝ) (o : Bool) (Y : 𝑲 → E) :=
  ∀ k u v, G k u v ≠ 0 →
    H k u v = (-(base w φ o (k+u+v) k u v):ℂ) • fourier Y (k+u+v)

theorem axis (hc : aligned 𝑮 H w φ o (Y o)) (σ : ℝ) (ζ k u : 𝑲) :
    (‖𝑮 k u (ζ-k-u)‖^2+2*(⟪𝑮 k u (ζ-k-u),H k u (ζ-k-u)⟫_ℂ).re)*
      PairLog.propagator σ k u (ζ-k-u) =
    atLeg σ w φ β o ζ k u*‖fourier (Y o) ζ‖^2 := by
  have h : k+u+(ζ-k-u)=ζ := by abel
  by_cases hg : 𝑮 k u (ζ-k-u) = 0
  · rw [hg]
    rw [Cumin.ideal,h,smul_eq_zero,Complex.ofReal_eq_zero] at hg
    rcases hg with hb|hy
    · simp [atLeg,Peony.change,hb]
    simp [hy]
  rw [hc k u _ hg,h,Cumin.ideal,h]
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Complex.conj_ofReal,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_neg,
    Complex.ofReal_re,RCLike.ofReal_eq_complex_ofReal,atLeg,Peony.change,base]
  ring

theorem total (f : 𝑲 → 𝑲 → 𝑲 → ℝ) :
    PairLog.total f = ∑ ζ, ∑ k, ∑ u, f k u (ζ-k-u) := by
  unfold PairLog.total
  rw [←Tulip.three (fun k u ζ => f k u (ζ-k-u))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => ?_
  exact (Equiv.sum_comp ((Equiv.subRight k).trans (Equiv.subRight u)) (f k u)).symm

theorem score (hc : aligned 𝑮 H w φ o (Y o)) (hw : 0 < w) (σ : ℝ) :
    cost σ 𝑮 H = w*𝑉^2*∑ ζ, correction σ w φ β o ζ * ‖fourier (Y o) ζ‖^2 := by
  have hv := volume_pos L
  rw [cost,total,mul_sum]
  refine sum_congr rfl fun ζ _ => ?_
  rw [correction,←mul_assoc,mul_div_cancel₀ _ (by positivity : w*𝑉^2 ≠ 0)]
  simp only [sum_mul,axis hc]

end Poppy
end Moat
