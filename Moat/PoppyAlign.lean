module

public import Moat.PoppySupport

/-! # Recovering the full pair response and the endpoint on the sampled support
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

local notation "𝒛" => Offset.value w
local notation "𝒞" => Peony.change (𝒛 v) (𝒛 𝒖) (𝑫 j) 𝑩
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)

local notation "𝒎" => entry σ w φ β ζ
local notation "𝑻" => Peony.trim w φ β
local notation "𝑷" => Peony.response L w φ β

local notation "𝓖" => (∑ i, Cumin.ideal w β i (Y i))
local notation "𝓒" => (Poppy.correction σ w φ β)
local notation "𝔄" => (w*𝑉^2*(n*𝑉))
local notation "𝔅" => (Lotus.area C * (7*C^4))

local notation "𝖓" => ((4*n:ℝ):ℂ)
local notation "𝜻" => (k+u+v)
local notation "𝕾" => spin L o (Hyssop.sign o (k+u+v))
local notation "𝜷" => (Dill.sample w β o (Hyssop.sign o (k+u+v)) (k-(k+u+v)) u)
variable {m : Site L → Site L → ℝ}

local notation "𝕆" => (Flux.outgoing m (𝑹+𝑰))
local notation "𝖋" => (𝖓 • PairLog.triple 𝕆)
local notation "𝔜" => (fourier (Y o) 𝜻)

theorem omit_end (hd : Tame C φ) (hw : 0 < w) (hc : C*w ≤ 1)
    (hu : 𝑶 u) (hk : jac o k + 8*(C*w) < p^6) (n : ℝ) (Y : Bool → Site L → E) :
    Hyssop.ideal w n φ Y (k+u) v = 0 := by
  by_contra h
  obtain ⟨i,hi,-⟩ := Hyssop.live h
  have ha := Tansy.small hw hd hc hi
  have hh := gap_shift (k+u) 0 (-k)
  rw [show k+u+ -k=u by abel,zero_add] at hh
  have hm := (abs_le.mp (Coral.slide o u (-k))).2
  rw [Sill.jac_neg] at hm
  linarith only [ha,hh,hm,hk,hu.1.1 o]

theorem scalar {c d e : ℝ} (hn : 0 < n) (X : E) :
    𝖓 • (((-1:ℝ):ℂ) • (𝖓⁻¹ • (c:ℂ) • X) +
      ((-1:ℝ):ℂ) • (𝖓⁻¹ • (e:ℂ) • X) + ((-1:ℝ):ℂ) • (𝖓⁻¹ • (d:ℂ) • X)) =
      (-(c+d+e:ℝ):ℂ) • X := by
  have h : 𝖓 ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,smul_neg,smul_add,
    smul_inv_smul₀ h,Complex.ofReal_add,add_smul]
  abel

theorem aligned_of (hw : 0 < w) (hd : Tame C φ) (hc : C*w ≤ 1)
    (hs : Active θ w Y) (hw' : w ≤ 1/4) (ht : θ ≤ 1/8)
    (hn : 0 < n) (hu : 𝑶 u) (hv : 𝑶 v) (hk : jac o k + 8*(C*w) < p^6)
    (hy : 𝔜 ≠ 0) (hm : m k u = -1 ∧ m u v = -1 ∧ m v k = -1) :
    𝖋 k u v = (-(base w φ o 𝜻 k u v):ℂ) • 𝔜 := by
  have h₁ := Tulip.one hs hw' ht hy p n v
  have h₂ := Tulip.one hs hw' ht hy p n u
  have h₃ := Sage.endpoint hs hw' ht hy n φ k
  have h₄ : 𝑹 (u+v) k = 0 := by
    rw [Flax.model,ite_eq_right]
    intro hh
    linarith only [hk,hh.1.1 o,mul_pos (zero_lt_one.trans_le hd.one) hw]
  rw [add_sub_cancel_right,Cress.weight,ite_eq_left hv] at h₁
  rw [show 𝜻-u=v+k by abel,Cress.weight,ite_eq_left hu] at h₂
  rw [show 𝜻-k=u+v by abel] at h₃
  simp only [Pi.smul_apply,PairLog.triple,Flux.outgoing,Pi.add_apply,hm.1,hm.2.1,hm.2.2,
    h₁,h₂,h₃,h₄,omit_end hd hw hc hu hk,show 𝑰 (v+k) u=0 from
      (congrArg (fun P => 𝑰 P u) (add_comm ..)).trans (omit_end hd hw hc hv hk n Y),
    zero_add,add_zero]
  rw [base,show 𝜻-k=u+v by abel,add_comm (target w o u)]
  exact scalar hn 𝔜

end Poppy
end Moat
