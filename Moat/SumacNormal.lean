module

public import Moat.SumacSteps
public import Moat.SumacScalar

/-! # Joint one-, two- and three-creation bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sumac
open Moat.Cradle
variable {X I : Type} [Fintype X] [Fintype I] {H : I → X → ℂ}
    {w : I → ℝ} {r e : ℝ} {f : I → Wave X} {V : I → I → Wave X}
    {T : I → I → I → Wave X}

set_option maxHeartbeats 900000
local notation "𝑴" => amount T
local notation "𝑺" => surface w T
local notation "𝑨" => front w V
local notation "𝑫" => net w (drift H f)
local notation "𝑭" => first H w T
local notation "𝑮" => second H w T
local notation "𝑯" => third H w T
local notation "𝑷" => mid H w V
local notation "𝑸" => back H w V
local notation "𝜌" => (1/e)
local notation "𝑹" => rest H f V T
local notation "𝑼" => joined H V T
local notation "𝑾" => joined H V (double T)


theorem prices (hw : ∀ i, 1 ≤ w i) :
    0 ≤ surface w T ∧ 0 ≤ first H w T ∧ 0 ≤ second H w T ∧ 0 ≤ third H w T := by
  have hp (i : I) := zero_lt_one.trans_le (hw i)
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hp i).le (signs hw H _).1,
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (div_pos (hp i) (hp j)).le
      (signs hw H _).1,
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (div_pos (hp i) (hp j)).le
      (signs hw H _).2.1,
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (div_pos (hp i) (hp j)).le
      (signs hw H _).2.2⟩

theorem normal (hH : Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hw : ∀ i, 1 ≤ w i) (he : 0 < e) (he' : e ≤ 1) (hT : Sym T) :
    ‖build H f V T‖^2 ≤ r*size f + 2*r^2*Cradle.mass V + 6*r^3*𝑴 +
      (128*e*(𝑨+𝑺)+(512/e)*(𝑫+𝑷+𝑸+𝑭+𝑮+𝑯)) := by
  have hp (i : I) := zero_lt_one.trans_le (hw i)
  obtain ⟨ha,hm,hb⟩ := signs hw H V
  obtain ⟨hs,h₁,h₂,h₃⟩ := prices (H:=H) (T:=T) hw
  have h₀ := scalar hr hr' he he' ha hs (net_nonneg hp (drift H f)) hm hb h₁ h₂ h₃
  rw [build,expand hH]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (size_le hH hr hw he he') (zero_le_one.trans hr))
    (end_le hH hr hw he hT)).trans
      ((le_of_eq (Sumac.combine r e (size f) (Cradle.mass V) 𝑴 𝑨 𝑺 𝑫 𝑷 𝑸 𝑭 𝑮 𝑯)).trans
        (add_le_add le_rfl h₀))

end Sumac
end Moat
