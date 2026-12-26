module

public import Moat.MicaWeight
public import Moat.QuillCharge

/-! # A uniform additive bound on the entire logarithmic remainder of a return row
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Chords Moat.Shear Moat.Spectral Moat.Compass Moat.PairLog
variable {L : ℕ} [NeZero L] {k q : Site L}
    {α B w T t p r b σ η ρ δ : ℝ} {o : Bool}
local notation "𝑉" => volume L

variable {f μ : Site L → ℝ} {a : ℝ}
local notation "𝑱" => transverseMin α k
local notation "𝒕" => (g (momentum k)/w)
local notation "𝒙" => Orchard.distance σ w k
local notation "𝓒" => (4*π*jac o k)
local notation "𝑷₀" => PairLog.loss (transverseMin α k) w (PairLog.radius σ k)

open Moat.Fiber
variable {F : Site L → ℝ}

def error (α σ w : ℝ) (F : Site L → ℝ) (k : Site L) :=
  (PairLog.tax w k * PairLog.loss (transverseMin α k) w (PairLog.radius σ k)) * F k

def extra : ℝ := π*10^70 * (66*108000)
def leading (η : ℝ) := (1/2+η)*Contour.phaseI
def price (a w η : ℝ) := (log (1/w)+3*π*a)*leading η + extra

theorem summed (hw : 0 < w) (hα : 0 < α) (hα' : α ≤ 1)
    (hσ : 0 < σ) (hσ' : (σ/w)^2 ≤ α) (hσ₁ : σ ≤ B*w) (hl : 1 ≤ σ*L)
    (ht : B*w ≤ α^2)
    (hη : 0 ≤ η) (hη' : η*(1+B)^2 ≤ 1) (hρ : 0 ≤ ρ)
    (hs : Fiber.Stable true α B η ρ) (hf : Fiber.Fits true o α B w ρ F) :
    ∑ k, error α σ w F k ≤ 66*108000*w*𝑉 := by
  have he : ∀ k ∈ (univ : Finset (Site L)), k ∉ shell L (B*w) → error α σ w F k = 0 := by
    intro k _ hk
    have h : F k = 0 := by
      by_contra hn
      have hh := ((hf k).2 hn).1.2
      rw [turn_height] at hh
      exact hk (mem_shell.mpr hh)
    rw [error,h,mul_zero]
  rw [←sum_subset (subset_univ _) he]
  refine (sum_le_sum (fun k _ => weighted hw hα hα' hσ hσ' hη hη' hρ hs (hf k))).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (Orchard.weighted hw hσ hσ₁ hl ht hα hα')
    (by norm_num : (0:ℝ) ≤ 66)).trans_eq (by ring)

theorem billed (ha : 0 ≤ a) (hw' : w ≤ 1)
    (h : Fiber.Mesh L α B w ρ) (hα' : α ≤ 1)
    (hσ : 0 < σ) (hσ' : (σ/w)^2 ≤ α) (hσ₁ : σ ≤ B*w) (hl : 1 ≤ σ*L)
    (hη : 0 < η) (hη' : η*(1+B)^2 ≤ 1) (hρ : 0 ≤ ρ)
    (hs : Fiber.Stable true α B η ρ) (hf : Fiber.Fits true o α B w ρ F) :
    ∑ k, Flux.charge a σ w α k * F k ≤ price a w η * w * 𝑉 := by
  have he := log_nonneg ((one_le_div h.width).mpr hw')
  have ht : B*w ≤ α^2 := by
    linarith only [h.small,Atlas.step_pos L,mul_pos h.range h.width]
  have hi := summed h.width h.alpha hα' hσ hσ' hσ₁ hl ht hη.le hη' hρ hs hf
  have hj := Fiber.oriented h hs hη hf
  calc
    _ = (log (1/w)+3*π*a) * ∑ k, F k + π*10^70 * ∑ k, error α σ w F k := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun k _ => by unfold Flux.charge Flux.tariff error;ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hj (by positivity))
        (mul_le_mul_of_nonneg_left hi (by positivity))).trans_eq (by unfold price leading extra;ring)

end Mica
end Moat
