module

public import Moat.LoamTail
public import Moat.MicaPrice
public import Moat.LimeFlux

/-! # Trim both the singular angle and the two ends of the radial variable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loam
open Moat.Chords Moat.Shear Moat.Spectral Moat.Compass
variable {L : ℕ} [NeZero L] {k v P : Site L} {o : Bool}
    {α B w T t p r b σ η ρ δ e a : ℝ}
local notation "𝑉" => volume L

def cut (p w : ℝ) (k : Site L) :=
  Fiber.Far (p^6) (1/p) w k ∧ p^6*w ≤ height k

theorem limit : Tendsto drift (𝓝[>] 0) (𝓝 0) := by
  have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have ht : Tendsto (fun p : ℝ => p*2) (𝓝[>] 0) (𝓝 (0*2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.mul continuousAt_const)
  unfold drift
  simpa only [Function.comp_def,id_eq,one_mul,one_div,div_eq_mul_inv,inv_inv,zero_mul,add_zero,
    mul_add,mul_comm (log _)] using ht.add hl

omit [NeZero L] in
theorem far (hp : 0 < p) (hp' : p ≤ 1) (hw : 0 < w) (hk : cut p w k) :
    Fiber.Far (1/(1/p^6)) (1/p^6) w k := by
  have he : p^6 ≤ p := by simpa using pow_le_pow_of_le_one hp.le hp' (by decide : 1 ≤ 6)
  rw [one_div_one_div]
  exact ⟨hk.1.1,hk.1.2.trans (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) he) hw.le)⟩

omit [NeZero L] in
theorem failed (hw : 0 < w) (ha : α ≤ p^6) (hs : σ ≤ p^6*w)
    (hk : ¬cut p w k) (hh : Orchard.distance σ w k ≤ 1/p) :
    transverseMin α k ≤ p^6 ∨ Orchard.distance σ w k ≤ p^6 := by
  rw [Orchard.distance,div_le_iff₀ hw] at hh
  rw [Orchard.distance,div_le_iff₀ hw]
  by_cases hv : height k ≤ p^6*w
  · exact .inr (max_le hs hv)
  have ht : ¬∀ o, p^6 ≤ jac o k :=
    fun h => hk ⟨⟨h,(le_max_right _ _).trans hh⟩,le_of_not_ge hv⟩
  push Not at ht
  obtain ⟨o,ho⟩ := ht
  have he : min (jac false k) (jac true k) ≤ jac o k := by
    cases o
    · exact min_le_left ..
    exact min_le_right ..
  exact .inl (max_le ha (by linarith only [he,ho,sq_nonneg (p^3)]))

theorem exterior (hw : 0 < w) (hσ : 0 < σ) (hs : σ ≤ T) (hl : 1 ≤ σ*L)
    (ht : T ≤ α^2) (hα : 0 < α) (hα' : α ≤ p^6) (hσ' : σ ≤ p^6*w)
    (hp : 0 < p) (hp' : p ≤ 1) :
    ∑ k ∈ shell L T with ¬cut p w k, Orchard.envelope α σ w k ≤ 67200*drift p*w*𝑉 := by
  have hv := volume_pos L
  have ht₁ (k : Site L) (_ : k ∈ shell L T) : α ≤ transverseMin α k := le_max_left ..
  have ht₂ (k : Site L) (_ : k ∈ shell L T) : σ/w ≤ Orchard.distance σ w k :=
    div_le_div_of_nonneg_right (le_max_left ..) hw.le
  have ht₃ (k : Site L) (hk : k ∈ shell L T) : Orchard.distance σ w k ≤ T/w :=
    div_le_div_of_nonneg_right (max_le hs (mem_shell.mp hk)) hw.le
  have ha := hα'.trans (pow_le_one₀ hp.le hp')
  refine (tail hα (by positivity) ht₁ ht₂ (fun k _ => (transverseMin_pos hα ha k).2)
    (by positivity) (Orchard.count hw hσ hs hl ht hα) ht₃ hp hp' (filter_subset _ _) ?_).trans_eq (by ring)
  exact fun _ hi => failed hw hα' hσ' (mem_filter.mp hi).2

end Loam
end Moat
