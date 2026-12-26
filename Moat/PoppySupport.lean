module

public import Moat.PoppySum

/-! # Position and separation of all three legs of the ideal transfer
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

theorem sample (hg : 𝑮 k u v ≠ 0) : 𝜷 ≠ 0 ∧ fourier (Y o) 𝜻 ≠ 0 := by
  simp only [Cumin.ideal,ne_eq,smul_eq_zero,Complex.ofReal_eq_zero,not_or] at hg
  exact hg

theorem cuts (h : 𝑯) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) (hg : 𝜷 ≠ 0) : 𝑶 u ∧ 𝑶 v := by
  obtain ⟨hu,hv,-⟩ := Peony.retained h hb hc hp (show
    β (Dill.point w (𝕾 (k-𝜻)) (𝕾 u)) ≠ 0 from hg)
  rw [other,←map_add,←map_neg,show -(u+(k-𝜻))=v by abel] at hv
  exact ⟨(Cress.preserve ..).mp hu,(Cress.preserve ..).mp hv⟩

theorem support (hL : 4 ∣ L) (h : 𝑯) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) (hw : C*w ≤ 1)
    (ht : θ ≤ x^360) (he : ε*w ≤ w/(16*C))
    (hr : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hy : Active θ (ε*w) Y) (hg : 𝑮 k u v ≠ 0) :
    𝑶 u ∧ 𝑶 v ∧ w/(8*C) ≤ height k ∧ height k ≤ 10*(C*w) ∧
    jac o k ≤ θ + 8*(C*w) := by
  have hw' := h.width
  have hc' := hb.pos
  obtain ⟨hu,hv⟩ := sample hg
  have ha := hy _ _ hv
  have hd : Dill.chosen C w θ o 𝜻 := ⟨ha.1.trans he,ha.2⟩
  have hr₀ : Dill.raw C w θ β o 𝜻 k u ≠ 0 := by rwa [Dill.raw,ite_eq_left hd]
  obtain ⟨h₁,h₂⟩ := cuts h hb hc hp hu
  have hm := Dill.short hb hw' hu
  have hq := gap_shift (k-𝜻) 0 𝜻
  rw [sub_add_cancel,zero_add] at hq
  have he' := he.trans (div_le_self hw'.le (by linarith only [hb.one]))
  refine ⟨h₁,h₂,Dill.high hL h hb (by linarith only [hc,h.bound,hc']) hw ht hr hr₀,?_,?_⟩
  · linarith only [change_g k 𝜻,ha.1,he',hm,hq,hw',le_mul_of_one_le_left hw'.le hb.one]
  linarith only [(abs_le.mp (Coral.slide o k 𝜻)).2,ha.2,hm,hq]

end Poppy
end Moat
