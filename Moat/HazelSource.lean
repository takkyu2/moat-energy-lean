module

public import Moat.HazelSquare
public import Moat.SkeinKinetic
public import Moat.PairKernel

/-! # Conservation of the exact canonical signal for a projected test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))


def changeOrder (w : ℝ) (F : Site L → Site L → E) (k p : Site L) :=
  project w (𝒈 k) (𝒈 p) (F k p) (F p k)

def test (w : ℝ) (χ f : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) :=
  changeOrder w (Stem.front χ f H T)

theorem ordered (w : ℝ) (χ f : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E)
    (k p : Site L) :
    test w χ f H T k p = ((χ (k+p)*f k*f p/L:ℝ):ℂ) •
      project w (𝒈 k) (𝒈 p) (fourier (Stem.blend H T k) (k+p)) (fourier (Stem.blend H T p) (k+p)) := by
  rw [test,changeOrder,Stem.front,Stem.front,add_comm p k,mul_right_comm (χ (k+p)) (f p),scaled]

theorem off {S : Finset (Site L)} (hf : ∀ p, f p ≠ 0 → p ∉ S)
    (w : ℝ) (χ : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E)
    (k p : Site L) (hk : test w χ f H T k p ≠ 0) : p ∉ S :=
  hf _ fun hp => hk (by simp [ordered,hp])

theorem signal_step (w s t : ℝ) (u v h : E) :
    (⟪project w s t u v,(s:ℂ) • h⟫_ℂ).re + (⟪project w t s v u,(t:ℂ) • h⟫_ℂ).re =
    (⟪u,(s:ℂ) • h⟫_ℂ).re + (⟪v,(t:ℂ) • h⟫_ℂ).re := by
  have he := congrArg (fun z => (⟪z,h⟫_ℂ).re) (conserve w s t u v)
  simp only [inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re] at he
  simpa only [inner_smul_right] using he

theorem exchange (F G : Site L → Site L → ℝ)
    (h : ∀ k p, F k p + F p k = G k p + G p k) :
    ∑ k, ∑ p, F k p = ∑ k, ∑ p, G k p := by
  have hh := sum_congr (s₁:=univ) rfl fun k _ =>
    sum_congr (s₁:=univ) rfl fun p _ => h k p
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f:=fun k p => F p k),sum_comm (f:=fun k p => G p k)] at hh
  linarith only [hh]

theorem signal (w r : ℝ) (F : Site L → Site L → Wave (Space I (Site L))) (ψ : Wave (Site L)) :
    Skein.direct r (changeOrder w F) ψ = Skein.direct r F ψ := by
  unfold Skein.direct
  apply exchange
  intro k p
  rw [Spectral.mode_comm ψ p k]
  exact signal_step w _ _ (F k p) (F p k) _

end Hazel
end Moat
