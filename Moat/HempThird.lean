module

public import Moat.HempIdeal

/-! # Controlling the last recoil leg by momentum conservation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hemp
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


variable {R : ℝ}
local notation "𝖕" => (16*R*w)
theorem last (hb : Dill.Tame C β) (hw : 0 < w) (hg : 𝜷 ≠ 0) :
    height v ≤ 10*(C*w) := by
  have hd := Dill.short hb hw hg
  have hh := (Dill.radial hb hw hg).2
  rw [show k-𝜻 = -(u+v) by abel,Cloud.gap_neg] at hd
  have hi := gap_shift (u+v) 0 (-u)
  rw [show u+v+ -u=v by abel,zero_add] at hi
  have ht := change_g v (-u)
  rw [Offset.height_neg] at ht
  linarith only [hd,hh,hi,ht,mul_pos hb.pos hw]

theorem strip (hL : 4 ∣ L) (h : 𝑯) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) (hw : C*w ≤ 1)
    (ht : θ ≤ x^360) (he : ε*w ≤ w/(16*C))
    (hr : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hy : Active θ (ε*w) Y) (hR : 64*C ≤ R) :
    ∀ k u v, 𝓖 k u v ≠ 0 → Cotton.strip 𝖕 k u ∧ height v ≤ 𝖕 := by
  intro k u v hg
  obtain ⟨o,ho⟩ := Oat.select (G:=fun i => Cumin.ideal w β i (Y i)) hg
  have hm := (Poppy.sample (o:=o) (Y:=Y) ho).1
  have hx := (Poppy.support hL h hb hc hp hw ht he hr hy (o:=o) ho).2.2.2.1
  have ht := mul_le_mul_of_nonneg_right hR h.width.le
  have hp := mul_pos hb.pos h.width
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [hx,ht,hp]
  · linarith only [(Dill.radial hb h.width hm).2,ht,hp]
  linarith only [last hb h.width hm,ht,hp]

end Hemp
end Moat
