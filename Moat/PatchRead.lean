module

public import Moat.PatchPay

/-! # Identifying the original hard-core test before and after normalization
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Ascent
variable {x z a b ε β δ : ℝ} {m n j : ℕ}
variable {N : ℕ} {ψ : Wave (Site L)} {h D U V H c : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Mirror
variable {Z : Type} [Fintype Z] {ω G : ℝ} {T : Site L → J → Op Z (Site L)}
    {F : Site L → Site L → J → ℝ}

def assemble (ω : ℝ) (T : Site L → J → Op Z (Site L)) : Family L Unit J :=
  fun y _ i => compress ω (T y i)

def score (ω d : ℝ) (T : Site L → J → Op Z (Site L)) (F : Site L → Site L → J → ℝ)
    (ψ : Wave (Site L)) := Spectral.level (bundle ψ (assemble ω T) (source F)) d

theorem score_eq (ω d G : ℝ) (T : Site L → J → Op Z (Site L))
    (F : Site L → Site L → J → ℝ) (ψ : Wave (Site L)) :
    Spectral.level (bundle ψ (pack ω G T) (source F)) d = (√G)⁻¹ * score ω d T F ψ := by
  simp only [Spectral.level,score,rect,bundle,pack,assemble,source,Spectral.atom,
    Fintype.sum_unique,compress,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,
    inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  ring

theorem bill_eq (ω α C a G : ℝ) (T : Site L → J → Op Z (Site L))
    (F : Site L → Site L → J → ℝ) (ψ : Wave (Site L)) (m : Site L → ℝ) :
    bill (bundle ψ (pack ω G T) (target α C a F)) (rank m m) =
      (√G)⁻¹ * Orbit.test ω (Trio.smooth (Cloud.part L a) (lift α C F)) T (rank m m) ψ := by
  simp only [bill,target,Fringe.read,Orbit.test,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem rescale (hG : 0 < G) {m : Site L → ℝ} {b : ℝ}
    (he : |Spectral.level (bundle ψ (pack ω G T) (source F)) d -
      bill (bundle ψ (pack ω G T) (target α C a F)) (rank m m)| ≤ b) :
    |score ω d T F ψ -
      Orbit.test ω (Trio.smooth (Cloud.part L a) (lift α C F)) T (rank m m) ψ| ≤ √G*b := by
  rw [score_eq,bill_eq,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (√G)⁻¹)] at he
  exact (inv_mul_le_iff₀ (by positivity : 0 < √G)).mp he

end Patchwork
end Moat
