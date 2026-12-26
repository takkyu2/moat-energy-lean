module

public import Moat.PoppyBound
public import Moat.PoppyRotate

/-! # Endpoint motion costs only the smooth cell displacement on the recoil support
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

def drift (C ε x : ℝ) := Lotus.area C * (84*C^5*Sage.slide C ε x)

theorem freeze (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C))
    (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1) (hσ : 0 ≤ σ) (hs' : 4*C*σ ≤ w)
    (hz : height ζ ≤ ε*w) (hq : ‖land ζ-LZ.Q‖ ≤ x^350)
    (j v : Site L) :
    |entry σ w φ β ζ j v - Peony.trim w φ β j v| ≤ 84*C^5*𝒔 := by
  have hx := h.pos
  have hC := hb.pos
  have ht : 0 ≤ 𝒔 := by unfold Sage.slide; positivity
  by_cases hj : β (Dill.point w j v) = 0
  · simp only [entry,Peony.trim,Peony.change,hj,mul_zero,zero_mul,zero_pow,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,zero_div,abs_zero]
    positivity
  obtain ⟨ha,ha',hu⟩ := bound h hd hb hc hp hj
  have hh := Sage.prop (v:=v) (j:=j) hL h (Dill.tame_slice hb (land v) (radialIndex w v))
    (by linarith only [hc,h.bound,hC]) he hs hz hq hσ hs' hj
  rw [entry,Peony.trim,div_eq_mul_inv,←mul_sub,abs_mul]
  exact (mul_le_mul ha (hh.trans (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 12*C*𝒔))) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem shifted (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C))
    (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1) (hσ : 0 ≤ σ) (hs' : 4*C*σ ≤ w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (hz : height ζ ≤ ε*w) (hq : ‖land ζ-LZ.Q‖ ≤ x^350) :
    |Offset.avg w 𝒎 - 𝑷| ≤ drift C ε x := by
  have hx := h.pos
  have hC := hb.pos
  have hw := h.width
  have hv := volume_pos L
  have ht : 0 ≤ 𝒔 := by unfold Sage.slide; positivity
  rw [Peony.response,Offset.avg,Offset.avg,←sub_div,←sum_sub_distrib,abs_div,
    abs_of_pos (by positivity : 0 < w^3*𝑉^2)]
  simp only [←sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)) (by positivity)).trans ?_
  refine Peony.size (W:=fun j v => |𝒎 j v-𝑻 j v|) hb hw hh hl (by positivity) ?_
    (freeze hL h hd hb hc hp he hs hσ hs' hz hq)
  intro j v hn hm
  simp [entry,Peony.trim,Peony.change,hm] at hn

theorem result (hL : 4 ∣ L) (h : 𝑯) (hd : Tame C φ) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C))
    (he : 0 ≤ ε) (hs : 4*C*𝒔 ≤ 1) (hσ : 0 ≤ σ) (hs' : 4*C*σ ≤ w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (he' : ε ≤ 1) (hz : height ζ ≤ ε*w) (hq : jac o ζ ≤ x^360) :
    |correction σ w φ β o ζ - 𝑷| ≤ drift C ε x := by
  have hh' := Hyssop.close h (hz.trans (mul_le_of_le_one_left h.width.le he')) hq
  rw [rotated h.width]
  exact shifted hL h hd hb hc hp he hs hσ hs' hh hl (by rw [spin_height];exact hz) hh'

end Poppy
end Moat
