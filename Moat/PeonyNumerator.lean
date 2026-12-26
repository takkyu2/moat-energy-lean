module

public import Moat.PeonyPatch

/-! # Joint change in the signed trimer numerator and the squared recoil weight
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Peony




open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q : Momentum} {a b c r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑸" => arc e (Prod.fst u)
local notation "𝒁" => 2*Offset.value w P*Offset.value w (other P j)
local notation "𝑨" => Cove.denom w j P
local notation "𝒚" => (D,u)


local notation "𝑫" => Offset.endpoint w d
local notation "𝑭" => Far (p^6) (1/p) w
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))

variable {β : Transfer.Point → ℝ}
local notation "𝑩" => β (Dill.point w j P)
local notation "𝑬" => β (Transfer.atArc e (D,u))
local notation "𝒁₀" => (mix (Offset.value w P) (Offset.value w (other P j)))
local notation "𝑪" => (cost (momentum P))
local notation "𝒞" => (cost 𝑸)
local notation "𝒜" => (a₀ D 𝑸 (Prod.snd u))
local notation "𝑹" => (J 𝑸 / J (Ribbon.point e w u))
set_option maxHeartbeats 800000

variable (h : Both x L (p^6) (1/p) w e u D P j)
include h

local notation "𝒩" => (𝒁₀ (𝑫 j-𝑩) - 𝒁₀ (𝑫 j))
local notation "𝒯" => (𝒎 (d D-𝑬) - 𝒎 (d D))

theorem numerator (hd : Tame C d) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/x) :
    |𝒩| ≤ 2/x^3 ∧ |𝒩-𝒯| ≤ 2*x^24 := by
  have hx := h.pos
  have hC := hb.pos
  have hi := hd.mono (show C ≤ 1/x by linarith only [hc,hC])
  have ht := cost_inside e u.1 h.base
  obtain ⟨ha,ha',he⟩ := combined h hd hb hc
  have hg := mix_diff h.toSmall h.left_value (response_bound ht _) h.right_value
    (response_bound ht _) ha ha' ((Gauge.cell_pair h.toHit).rad.trans h.mono)
      h.partner_response he
  have hm := Offset.mix_bound h.toSmall h.left_value h.right_value ha
  have hn : |𝒁₀ (𝑫 j)| ≤ 1/x^3 := h.num_bound hi
  have hn' : |𝒁₀ (𝑫 j)-𝒎 (d D)| ≤ x^24 := h.num_diff hi
  refine ⟨(abs_sub ..).trans ((add_le_add hm hn).trans_eq (by ring)),?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp hn']

theorem third (hL : 4 ∣ L) (hd : Tame C d) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/x) :
    |𝒩/𝑨| ≤ 2/x^5 ∧ |𝒩/𝑨 - 𝒯/𝒜| ≤ 4*x^19 := by
  have hx := h.pos
  by_cases hj : 𝑩 ≠ 0 ∨ 𝑬 ≠ 0
  · obtain ⟨ha,ha'⟩ := floors h hL hb hc hj
    obtain ⟨hm,hn⟩ := numerator h hd hb hc
    constructor
    · rw [abs_div,abs_of_pos ((sq_pos_of_pos hx).trans_le ha)]
      exact (div_le_div₀ (by positivity) hm (by positivity) ha).trans_eq (by field_simp)
    refine (Gauge.fraction (pow_pos hx 2) ha ha' _ _).trans ?_
    refine (add_le_add (div_le_div_of_nonneg_right hn (sq_nonneg _))
      (div_le_div_of_nonneg_right (mul_le_mul hm (Dune.shift_den h hL)
        (abs_nonneg _) (by positivity)) (sq_nonneg _))).trans ?_
    rw [show 2*x^24/x^2=2*x^22 by field_simp,show 2/x^3*x^26/(x^2)^2=2*x^19 by field_simp]
    linarith only [h.mono (i:=19) (j:=22)]
  push Not at hj
  rw [hj.1,hj.2,sub_zero,sub_self,zero_div,sub_zero,sub_self,zero_div,sub_zero,abs_zero]
  constructor <;> positivity

theorem fourth (hb : Dill.Tame C β) (hc : C ≤ 1/x) :
    |𝑩^2/(2*𝑪)| ≤ 1/x^3 ∧ |𝑩^2/(2*𝑪)-𝑬^2/(2*𝒞)| ≤ 2*x^19 := by
  have hx := h.pos
  have ht := Gauge.cell_pair h.toHit
  have hu : x ≤ 2*𝑪 := by linarith only [hx,ht.left]
  have hv : x ≤ 2*𝒞 := by linarith only [hx,ht.right]
  have hi := hb.mono hc
  have ha : |𝑩^2| ≤ 1/x^2 := by
    rw [abs_pow,show 1/x^2=(1/x)^2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi.bound _) _
  constructor
  · rw [abs_div,abs_of_pos (hx.trans_le hu)]
    exact (div_le_div₀ (by positivity) ha hx hu).trans_eq (by field_simp)
  have hk : 1/x ≤ 3/x := div_le_div_of_nonneg_right (by norm_num) hx.le
  have he := square_diff h.toSmall ((hi.bound _).trans hk) ((hi.bound _).trans hk)
    ((recoil h hb hc).trans h.mono)
  have hd : |2*𝑪-2*𝒞| ≤ x^34 := by
    rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left ht.dc (by norm_num : (0:ℝ) ≤ 2)).trans h.drop
  refine (Gauge.fraction hx hu hv _ _).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right he hx.le)
    (div_le_div_of_nonneg_right (mul_le_mul ha hd (abs_nonneg _) (by positivity))
      (sq_nonneg _))).trans ?_
  rw [show x^25/x=x^24 by field_simp,show 1/x^2*x^34/x^2=x^30 by field_simp]
  linarith only [h.mono (i:=19) (j:=24),h.mono (i:=19) (j:=30)]

end Peony
end Moat
