module

public import Moat.AspenResolve
public import Moat.OliveWeight

/-! # Comparing the occupations of two private copies
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mimosa
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Sorrel
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    {F G : I → X → ℂ} {B : J → X → ℂ} {C : K → X → ℂ} {a b e : ℝ}
    {v w : Wave X}
set_option maxHeartbeats 800000


open Moat.Guard (trace)

def Match (F G : I → X → ℂ) (v : Wave X) := ∀ i, lower (F i) v = lower (G i) v

theorem Match.mass (h : Match F G v) : localMass F v = localMass G v := by
  simp only [localMass,h _]

theorem Match.cross (h : Match F G v) (hs : Apart F G) :
    (⟪occ F v,occ G v⟫_ℂ).re = twice F v := by
  rw [occ_right,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hs.lower,←h i,occ_left,←occ_right,occ_mass]
  rfl

theorem Match.pair (h : Match F G v) : twice F v = twice G v := by
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [h i,lower_comm (F j) (G i),h j,lower_comm (G i)]

theorem square (F : I → X → ℂ) (v : Wave X) :
    ‖occ F v‖^2 ≤ trace F*localMass F v + twice F v := by
  rw [occ_apply,create]
  refine add_le_add (trace_gram _ _) ?_
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by rw [lower_comm (F i),inner_norm_sq]

theorem Match.distance (h : Match F G v) (hs : Apart F G) :
    ‖occ F v-occ G v‖^2 ≤ (trace F+trace G)*localMass F v := by
  rw [norm_sub_sq (𝕜:=ℂ)]
  change _ - 2*(⟪occ F v,occ G v⟫_ℂ).re + _ ≤ _
  rw [h.cross hs]
  have hu := square G v
  rw [←h.mass,←h.pair] at hu
  linarith only [hu,square F v]

theorem commute (hs : Apart F B) (v : Wave X) :
    occ F (occ B v) = occ B (occ F v) := by
  have hh (u : Wave X) : ⟪u,occ F (occ B v)⟫_ℂ = ⟪u,occ B (occ F v)⟫_ℂ := by
    rw [occ_right,occ_right]
    simp only [hs.flip.lower,hs.lower,occ_right]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rw [lower_comm (F i) (B j),lower_comm (F i) (B j)]
  exact ext_inner_left ℂ hh

end Mimosa
end Moat
