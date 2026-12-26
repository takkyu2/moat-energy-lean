module

public import Moat.LarchAttain

/-! # A regular angular leg survives every trimer repair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pollen
open Contour Chords Fiber Ribbon Offset Tiles Bristle
open Shear hiding Arc axis
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β Z₀ C v ε : ℝ} {d : Momentum → ℝ}
    {T U : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓜" => TripleSquare.legs 𝑺 (Tiles.mass w)
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
local notation "𝓕" => Far (2*a) (1/a) w
local notation "𝜺" => endpointAt w d
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝓣" => Larch.trimer (L:=L) x a w t v β Z₀ d
local notation "𝓤" => Larch.change (L:=L) x a w t v β Z₀ d
local notation "𝕄" => TripleSquare.weight 𝑺 (Tiles.mass w)
local notation "𝕲" => TripleSquare.weight 𝑺 𝑫
local notation "𝑨" => Larch.gain L a w
set_option exponentiation.threshold 5000
def active (Q : Site L) (a : ℝ) (T : Duet.Kernel L) : Prop :=
  ∀ p q, T p q ≠ 0 → a ≤ axis p ∨ a ≤ axis q ∨ a ≤ axis (Q-p-q)

omit [NeZero L] in
theorem sweep_zero {Q : Site L} (h : ∀ p q, axis p < a → axis q < a → T p q = 0)
    (hp : axis p < a) (hq : axis q < a) (hk : axis (Q-p-q) < a) :
    Weave.sweep Q T p q = 0 := by
  simp only [Weave.sweep,Weave.last,h _ _ hp hq,h _ _ hq hp,h _ _ hp hk,h _ _ hk hp,
    h _ _ hq hk,h _ _ hk hq,add_zero]

theorem fan_zero (h : Frame x L a w) (hb : a ≤ Tube.margin β) (f : Site L → ℝ)
    (hp : axis p < a) (hq : axis q < a) (hk : axis (𝑺-p-q) < a) :
    Loom.repair w β Z₀ f p q = 0 := by
  refine sweep_zero (fun i j _ hj => ?_) hp hq hk
  have hz : Loom.fan w β Z₀ (i-𝑺) j = 0 := by
    by_contra hh
    have hu := (Loom.fan_support hh).1
    rw [Scatter.jac,(Atlas.trig (dvd_trans (by decide : 2 ∣ 4) h.box) _).2] at hu
    exact hj.not_ge (hb.trans hu)
  rw [Loom.deposit,hz,mul_zero,zero_div]

omit [NeZero L] in
theorem star_zero (U : Duet.Kernel L) (f : Site L → ℝ)
    (hp : axis p < a) (hq : axis q < a) (hk : axis (𝑺-p-q) < a) :
    Bristle.star x a w U f p q = 0 := by
  exact sweep_zero (fun _ _ hi _ => ite_eq_right (fun h => hi.not_ge h.1)) hp hq hk

theorem support (h : Frame x L a w) (hb : a ≤ Tube.margin β) : active 𝑺 a 𝓣 := by
  intro p q ht
  by_contra! hc
  obtain ⟨hp,hq,hk⟩ := hc
  have he (k : Site L) (hh : axis k < a) : ¬𝓕 k := fun hh' => hh.not_ge (h.selected hh').1
  have hz : 𝑲 p q = 0 := by
    simp only [Barb.kernel,Barb.numerator,TripleSquare.legs,Barb.gate,Barb.flag,
      ite_eq_right (he p hp),ite_eq_right (he q hq),ite_eq_right (he _ hk),zed_zero (he p hp),
      zed_zero (he q hq),zed_zero (he _ hk),add_zero,zero_div,mul_zero]
  apply ht
  simp only [Larch.trimer,Pi.smul_apply,Larch.kernel,Pi.sub_apply,Larch.repair,
    Pi.add_apply,hz,fan_zero h hb _ hp hq hk,star_zero _ _ hp hq hk,
    add_zero,sub_zero,smul_zero]

end Pollen
end Moat
