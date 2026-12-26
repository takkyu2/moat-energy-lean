module

public import Moat.PoppyAlign

/-! # The signed improvement for the complete model pair and endpoint channels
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
theorem model (hL : 4 ∣ L) (h : 𝑯) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) (hw : C*w ≤ 1)
    (ht : θ ≤ x^360) (he : ε*w ≤ w/(16*C))
    (hr : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hy : Active θ (ε*w) Y)
    (hd : Tame C φ) (hw' : w ≤ 1/4) (ht' : θ ≤ 1/8) (hn : 0 < n)
    (hk : θ+16*(C*w) < p^6)
    (hm : ∀ k u, w/(8*C) ≤ height k ∨ p^6*w ≤ height k →
      w/(8*C) ≤ height u ∨ p^6*w ≤ height u → m k u = -1) (o : Bool) :
    aligned (Cumin.ideal w β o (Y o)) 𝖋 w φ o (Y o) := by
  intro k u v hg
  obtain ⟨hu,hv,ha,-,hh⟩ := support hL h hb hc hp hw ht he hr hy hg
  have he' := he.trans (div_le_self h.width.le (by linarith only [hb.one]))
  have hs : Active θ w Y := fun i ζ hi => ⟨(hy i ζ hi).1.trans he',(hy i ζ hi).2⟩
  refine aligned_of h.width hd hw hs hw' ht' hn hu hv ?_ (sample hg).2
    ⟨hm _ _ (Or.inl ha) (Or.inr hu.2),hm _ _ (Or.inr hu.2) (Or.inr hv.2),
    hm _ _ (Or.inr hv.2) (Or.inl ha)⟩
  linarith only [hh,hk]

theorem model_bound (hL : 4 ∣ L) (h : 𝑯) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) (hw : C*w ≤ 1)
    (ht : θ ≤ x^360) (he : ε*w ≤ w/(16*C))
    (hr : 2*C*(w/(8*C)+w/(16*C)+4*x^350*(4*(C*w))) ≤ w)
    (hy : Active θ (ε*w) Y)
    (hd : Tame C φ) (hw' : w ≤ 1/4) (ht' : θ ≤ 1/8) (hn : 0 < n)
    (hk : θ+16*(C*w) < p^6)
    (hm : ∀ k u, w/(8*C) ≤ height k ∨ p^6*w ≤ height k →
      w/(8*C) ≤ height u ∨ p^6*w ≤ height u → m k u = -1)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (hs : 4*C*𝒔 ≤ 1) (hσ : 0 ≤ σ) (hs' : 4*C*σ ≤ w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (hm' : |𝑴 - n*𝑉| ≤ ε*(n*𝑉)) :
    cost σ 𝓖 𝖋 ≤ (𝑷 + loss C ε x)*𝔄 := by
  exact upper hL h hd hb hc hp he₀ hs hσ hs' hh hl he₁ hw' ht' ht hy hn hm'
    (model hL h hb hc hp hw ht he hr hy hd hw' ht' hn hk hm)

end Poppy
end Moat
