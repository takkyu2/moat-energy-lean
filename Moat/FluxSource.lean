module

public import Moat.SkeinBill
public import Moat.SkeinKinetic
public import Moat.ConduitShift

/-! # The uncreated third-leg source and its real row vector
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

def collapse (W : Site L → J × H → ℝ) (Q : J → H → Site L → ℝ)
    (P v : Site L) (j : J) :=
  ∑ h, W P (j,h)*Q j h v

def modes (T : Skein.Input L J E) (ζ : Site L) (j : J) :=
  fourier (fun y => T y j) ζ

def source (M : Site L → Site L → J → ℝ) (T : Skein.Input L J E)
    (P v : Site L) := ∑ j, (M P v j:ℂ) • modes T (P+v) j

def outgoing (m : Site L → Site L → ℝ) (U : Site L → Site L → E)
    (k q v : Site L) := (m k q:ℂ) • U (k+q) v

def incoming (r : ℝ) (V : Site L → J → Op I (Site L)) (ψ : Wave (Site L)) :=
  fun y j => V y j (record I r ψ)

theorem contract (hm : ∀ k q, |m k q| ≤ 1) (U : Site L → Site L → E)
    (k q v : Site L) : ‖outgoing m U k q v‖ ≤ ‖U (k+q) v‖ := by
  rw [outgoing,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm k q)

theorem read (W : Site L → J × H → ℝ) (Q : J → H → Site L → ℝ)
    (T : Skein.Input L J E) (m : Site L → Site L → ℝ)
    (k q v : Site L) (z : E) :
    (⟪outgoing m (source (collapse W Q) T) k q v,z⟫_ℂ).re =
      m k q*∑ j, ∑ h, W (k+q) (j,h) *
        (Q j h v*(⟪modes T (k+q+v) j,z⟫_ℂ).re) := by
  simp only [outgoing,source,collapse,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,sum_inner,Complex.re_sum,sum_mul,mul_assoc]

theorem energy (T : Skein.Input L J E) :
    (∑ j, ∑ ζ, ‖modes T ζ j‖^2) = ∑ y, ∑ j, ‖T y j‖^2 := by
  simp_rw [modes,parseval]
  exact sum_comm

end Flux
end Moat
