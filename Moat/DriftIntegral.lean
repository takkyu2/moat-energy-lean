module

public import Moat.DriftCover

/-! # Exact translation of a localized integral at each moving root
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {v : Bool → Momentum} {d : Bool}

attribute [local instance] LZ.plane_haar

theorem translate_box (x : ℝ) (q : Momentum) (v : Bool → Momentum) (i : Bool)
    (f : Momentum → ℝ) :
    (∫ k in box x q v i, f k) = ∫ k in box x q 0 i, f (k+v i) := by
  have hp := measurePreserving_add_right 𝕍 (v i)
  have he := (MeasurableEquiv.addRight (v i)).measurableEmbedding
  have hu := hp.setIntegral_preimage_emb he f (box x q v i)
  have hh : (fun k => k+v i) ⁻¹' box x q v i = box x q 0 i := by
    ext k
    rw [Set.mem_preimage,box_mem,base_mem,add_sub_add_right_eq_sub]
  rw [hh] at hu
  exact hu.symm

theorem integrate (h : Params x p q) (hv : Roots x p q v)
    {f : Momentum → ℝ} (hi : IntegrableOn f zone)
    (hz : ∀ k ∈ zone, 2*x^64 < radius q k → f k = 0) :
    (∫ k in zone, f k) =
      (∫ k in box x q 0 false, f (k+v false)) + (∫ k in box x q 0 true, f (k+v true)) := by
  have hh := Set.union_subset (box_zone h hv false) (box_zone h hv true)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero zone_compact.measurableSet hh
      (fun k hk => hz k hk.1 (lt_of_not_ge fun hm => hk.2 (cover h hv hk.1 hm))),
    setIntegral_union (box_disjoint h hv) measurableSet_closedBall
      (hi.mono_set (box_zone h hv false)) (hi.mono_set (box_zone h hv true)),
    translate_box x q v false,translate_box x q v true]

end Drift
end Moat
