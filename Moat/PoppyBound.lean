module

public import Moat.PeonyResult
public import Moat.PeonySize

/-! # Recoil support supplies the uniform denominator and numerator bounds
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

theorem bound (h : 𝑯) (hd : Tame C φ) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C)) (hj : 𝑩 ≠ 0) :
    |𝒞| ≤ 7*C^2 ∧ 0 ≤ 𝑨⁻¹ ∧ 𝑨⁻¹ ≤ C^2 := by
  have hc' := hb.pos
  have h₁ := hb.one
  obtain ⟨ha,ha',-⟩ := Peony.retained h hb hc hp hj
  have hz : |𝒛 v| ≤ C := (Offset.far_value h.alpha ha.1).trans h₁
  have hz' : |𝒛 𝒖| ≤ C := (Offset.far_value h.alpha ha'.1).trans h₁
  have hu : |𝑫 j| ≤ C := hd.bound _
  have ht : |𝑩| ≤ C := hb.bound _
  have hi := pow_le_pow_left₀ (by positivity) (hb.apart hj).2.2.1 2
  rw [sq_abs,div_pow,one_pow] at hi
  have hm : 1/C^2 ≤ 𝑨 := hi.trans (by
    unfold Cove.denom;linarith only [sq_nonneg (radialIndex w 𝒖),sq_nonneg (radialIndex w (𝑺+j))])
  have hm' : 0 < 𝑨 := lt_of_lt_of_le (by positivity) hm
  refine ⟨?_,by positivity,?_⟩
  · have hh : |𝒛 v+𝒛 𝒖+𝑫 j| ≤ 3*C :=
      (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add hz hz')) hu).trans_eq
        (by ring))
    unfold Peony.change
    refine (abs_sub ..).trans ?_
    rw [abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) ht 2) (mul_le_mul
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) hh (abs_nonneg _)
      (by positivity))).trans_eq ?_
    ring
  rw [←one_div]
  exact (one_div_le_one_div_of_le (by positivity) hm).trans_eq (one_div_one_div ..)

theorem uniform (h : 𝑯) (hd : Tame C φ) (hb : Dill.Tame C β)
    (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C))
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) :
    |Peony.response L w φ β| ≤ Lotus.area C * (7*C^4) := by
  have hf (j v : Site L) : Peony.trim w φ β j v ≠ 0 → β (Dill.point w j v) ≠ 0 := by
    intro hm he
    simp [Peony.trim,Peony.change,he] at hm
  have hg (j v : Site L) : |Peony.trim w φ β j v| ≤ 7*C^4 := by
    by_cases hu : Peony.trim w φ β j v = 0
    · rw [hu,abs_zero];positivity
    obtain ⟨ha,ha',he⟩ := bound h hd hb hc hp (hf j v hu)
    rw [Peony.trim,div_eq_mul_inv,abs_mul,abs_of_nonneg ha']
    exact (mul_le_mul ha he ha' (by positivity)).trans_eq (by ring)
  have hv := volume_pos L
  have hw := h.width
  unfold Peony.response Offset.avg
  rw [abs_div,abs_of_pos (by positivity : 0 < w^3*𝑉^2)]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)) (by positivity)).trans ?_
  exact Peony.size (W:=fun j v => |Peony.trim w φ β j v|) hb hw hh hl (by positivity)
    (fun j v hn => hf j v (abs_ne_zero.mp hn)) hg

end Poppy
end Moat
