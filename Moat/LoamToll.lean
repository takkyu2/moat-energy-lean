module

public import Moat.LoamCut

/-! # Small exterior charge for every admissible fitted response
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

def leak (p : ℝ) := π*10^70*(66*67200)*drift p

theorem vanishes : Tendsto leak (𝓝[>] 0) (𝓝 0) := by
  unfold leak
  simpa only [mul_zero] using limit.const_mul (π*10^70*(66*67200))

theorem nonnegative (hp : 0 < p) (hp' : p ≤ 1) : 0 ≤ leak p :=
  mul_nonneg (by positivity) (drift_pos hp hp').le

variable {F : Site L → ℝ}

theorem partial_sum (hw : 0 < w) (hα : 0 < α) (hα' : α ≤ p^6)
    (hσ : 0 < σ) (hσ' : (σ/w)^2 ≤ α) (hσ₁ : σ ≤ B*w) (hl : 1 ≤ σ*L)
    (ht : B*w ≤ α^2)
    (hη : 0 ≤ η) (hη' : η*(1+B)^2 ≤ 1) (hρ : 0 ≤ ρ)
    (hs : Fiber.Stable true α B η ρ) (hf : Fiber.Fits true o α B w ρ F)
    (hp : 0 < p) (hp' : p ≤ 1) (h₀ : σ ≤ p^6*w) :
    ∑ k, Lime.outside (cut p w) (Lime.charge α σ w) k * F k ≤ leak p*w*𝑉 := by
  have ha := hα'.trans (pow_le_one₀ hp.le hp')
  have he : ∀ k ∈ (univ : Finset (Site L)), k ∉ (shell L (B*w)).filter (fun k => ¬cut p w k) →
      Lime.outside (cut p w) (Lime.charge α σ w) k * F k = 0 := by
    intro k _ hk
    by_cases hh : cut p w k
    · simp [Lime.outside,hh]
    have h : F k = 0 := by
      by_contra hn
      have hg := ((hf k).2 hn).1.2
      rw [turn_height] at hg
      exact hk (mem_filter.mpr ⟨mem_shell.mpr hg,hh⟩)
    rw [h,mul_zero]
  rw [←sum_subset (subset_univ _) he]
  have hj := exterior hw hσ hσ₁ hl ht hα hα' h₀ hp hp'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hj
    (by positivity : 0 ≤ π*10^70*66)).trans_eq (by unfold leak;ring))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [Lime.outside,ite_eq_right (mem_filter.mp hk).2,Lime.charge,mul_assoc (π*10^70),
    mul_assoc (π*10^70)]
  exact mul_le_mul_of_nonneg_left (Mica.weighted hw hα ha hσ hσ' hη hη' hρ hs (hf k))
    (by positivity)

end Loam
end Moat
