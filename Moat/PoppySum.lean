module

public import Moat.PoppyFreeze

/-! # Mass and signed response of the two disjoint ideal recoil channels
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

theorem alone (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (h : 𝑮 k u v ≠ 0) (i : Bool) (hi : i ≠ o) : Cumin.ideal w β i (Y i) k u v = 0 := by
  have hy : fourier (Y o) (k+u+v) ≠ 0 := fun hh => h (by simp [Cumin.ideal,hh])
  simp [Cumin.ideal,Flax.alone hs hw ht hy i hi]

theorem disjoint (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (H : 𝑲 → 𝑲 → 𝑲 → E) (σ : ℝ) (β : Transfer.Point → ℝ) :
    cost σ (∑ i, Cumin.ideal w β i (Y i)) H =
      ∑ i, cost σ (Cumin.ideal w β i (Y i)) H := by
  unfold cost PairLog.total
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i k => ∑ u, ∑ v,
    (‖Cumin.ideal w β i (Y i) k u v‖^2+2*(⟪Cumin.ideal w β i (Y i) k u v,H k u v⟫_ℂ).re)*
      PairLog.propagator σ k u v)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s:=(univ : Finset Bool))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s:=(univ : Finset Bool))]
  refine sum_congr rfl fun v _ => ?_
  simp only [Finset.sum_apply]
  by_cases h : ∃ i, Cumin.ideal w β i (Y i) k u v ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i (fun l _ hl => alone hs hw ht hi l hl) (by simp),
      sum_eq_single i (by intro l _ hl; simp [alone hs hw ht hi l hl]) (by simp)]
  push Not at h
  simp [h]

theorem both (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (ha : ∀ i, aligned (Cumin.ideal w β i (Y i)) H w φ i (Y i)) (hw' : 0 < w) :
    cost σ 𝓖 H = w*𝑉^2*Tulip.score Y 𝓒 := by
  rw [disjoint hs hw ht,Tulip.score,sum_comm (s:=(univ : Finset (Site L))),mul_sum]
  exact sum_congr rfl fun i _ => score (ha i) hw' σ

def loss (C ε x : ℝ) := 2*drift C ε x+Lotus.area C*(7*C^4)*ε

theorem upper (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C))
    (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1) (hσ : 0 ≤ σ) (hs' : 4*C*σ ≤ w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (he' : ε ≤ 1)
    (hw : w ≤ 1/4) (ht : θ ≤ 1/8) (ht' : θ ≤ x^360)
    (hy : Active θ (ε*w) Y)
    (hn : 0 < n) (hm : |𝑴 - n*𝑉| ≤ ε*(n*𝑉))
    (ha : ∀ i, aligned (Cumin.ideal w β i (Y i)) H w φ i (Y i)) :
    cost σ 𝓖 H ≤ (𝑷 + loss C ε x)*𝔄 := by
  have hx := h.pos
  have hw' := h.width
  have hv := volume_pos L
  have hC := hb.pos
  have hy' : Active θ w Y := fun i ζ hi => ⟨(hy i ζ hi).1.trans
    (mul_le_of_le_one_left hw'.le he'),(hy i ζ hi).2⟩
  have h₁ := both hy' hw ht ha hw' (σ:=σ)
  have ht₀ : 0 ≤ drift C ε x := by unfold drift Sage.slide Lotus.area; positivity
  have hm₀ : 𝑴 ≤ 2*(n*𝑉) := by
    linarith only [le_of_abs_le hm,mul_le_of_le_one_left (by positivity : 0 ≤ n*𝑉) he']
  have hm' := mul_le_mul_of_nonneg_left hm₀ ht₀
  have hu := uniform h hd hb hc hp hh hl
  have h₂ : Tulip.score Y 𝓒 ≤ (𝑷+drift C ε x)*𝑴 := by
    apply Tulip.score_le
    intro i ζ hζ
    have hh₀ := hy i ζ hζ
    have hi := result hL h hd hb hc hp he hs hσ hs' hh hl he' hh₀.1 (hh₀.2.trans ht')
    linarith only [le_of_abs_le hi]
  have h₃ : 𝑷*(𝑴-n*𝑉) ≤ 𝔅*(ε*(n*𝑉)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hu hm (abs_nonneg _) (by unfold Lotus.area;positivity)
  rw [h₁,mul_left_comm (𝑷+_) (w*𝑉^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold loss
  linarith only [h₂,h₃,hm']

end Poppy
end Moat
