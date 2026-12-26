module

public import Moat.SageCompare
public import Moat.SageLoss

/-! # Uniform two-sided control of the signed endpoint correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sage
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H α B σ : ℝ}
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

local notation "𝑲" => Cress.weight p w false
local notation "𝕃" => Offset.high w C
local notation "𝑮" => (16*C^2)

open Moat.Fiber
local notation "𝑭" => Fiber.Far (p^6) (1/p) w
local notation "𝑬" => waste (p^6) (1/p) w
local notation "𝜌" => (wasteBound (p^6) (1/p))

def defect (C ε x p : ℝ) (φ : Momentum → ℝ) :=
  motionError C ε x + edgeError C p + Offset.error x (p^6) (1/p) (chart φ)

def gain (φ : Momentum → ℝ) := 2*(Transfer.charge φ 0-Transfer.charge 0 0)

theorem result (hL : 4 ∣ L) (h : 𝑯) (hφ : LZ.Profile φ)
    (hd : Tame C φ) (hc : 4*C ≤ 1/x) (hp : 0 < p) (hl : 1 ≤ p^6*w*L)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hs : 4*C*𝒔 ≤ 1)
    (hz : height ζ ≤ ε*w) (hq : jac o ζ ≤ x^360)
    (hσ : 0 ≤ σ) (hb : 4*C*σ ≤ w) :
    |correction σ p w φ o ζ - gain φ| ≤ defect C ε x p φ := by
  have hc' : C ≤ 1/x := by linarith only [hc,hd.one]
  have hh := Hyssop.close h (hz.trans (mul_le_of_le_one_left h.width.le he')) hq
  have hz' : height (𝑹₀ ζ) ≤ ε*w := by rwa [spin_height]
  have h₁ := Sage.center hL h hd hc' he hs hz' hh hσ hb hp
  have h₂ := Sage.tail hL h hd hc' hp hl
  have h₃ := Sage.near hL h hφ hd hc
  rw [rotated h.width,gain,defect,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem defect_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {X P E₀ : ι → ℝ} (hx : Tendsto X l (𝓝 0)) (hp : Tendsto P l (𝓝[>] 0))
    (he : Tendsto E₀ l (𝓝 0)) (hφ : LZ.Profile φ) (C : ℝ) :
    Tendsto (fun i => defect C (E₀ i) (X i) (P i) φ) l (𝓝 0) := by
  have hp₀ := tendsto_nhdsWithin_iff.mp hp |>.1
  have ha := hp₀.pow 6
  rw [zero_pow (by decide : 6 ≠ 0)] at ha
  have hb : Tendsto (fun i => 1/P i) l atTop := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hp
  have hu := Offset.error_zero hx ha hb (Sage.test hφ)
  have hs := (he.add (((hx.pow 350).const_mul 4).mul_const (4*C)))
  have hz : Tendsto (fun i => 128000 / (1/P i)) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
  have hh := ((ha.const_mul 24000000).add hz).add (ha.const_mul 8)
  simpa [defect,motionError,edgeError,wasteBound,Sage.slide] using
    (((hs.const_mul (960*C^5)).mul_const 32000).mul_const (2304*C^2) |>.add
      (((hh.const_mul 2).const_mul (160*C^4)).mul_const (2304*C^2))).add hu

end Sage
end Moat
