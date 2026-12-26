module

public import Moat.LimeCompare
public import Moat.LimeArc

/-! # Reserve only the principal logarithm before taking the trimer residual
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog Moat.Shear Moat.Compass
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D A b ρ : ℝ}
    {E I H : Type} [Fintype I] [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Site L → Site L → E} {m J g : Site L → Site L → ℝ}
    {W : Site L → I × H → ℝ} {Q : I → H → Site L → ℝ} {T : Skein.Input L I E}
local notation "𝑉" => volume L
local notation "𝜂" => (e*α/10^9)
local notation "𝑼" => Flux.source (Flux.collapse W Q) T
local notation "𝑱" => jacobian α 𝜂 σ

def principal (α e σ w : ℝ) (P _ : Site L) := rate w (jacobian α (e*α/10^9) σ P)

theorem pay (hA : 0 ≤ A)
    (h : ∀ j i, W P (j,i) ≠ 0 → Q j i v ≠ 0 →
      0 < J P v ∧ ∑ i, W P i^2 ≤ A*π*J P v) :
    (π*J P v)⁻¹*‖Flux.source (Flux.collapse W Q) T P v‖^2 ≤
      A*∑ i, ‖Flux.entry Q T P v i‖^2 := by
  by_cases he : 𝑼 P v = 0
  · simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg hA (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨j,i,hw,hq⟩ := Flux.witness he
  obtain ⟨hj,hb⟩ := h j i hw hq
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (Flux.diagonal ..).trans ?_
  exact (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring)

theorem reserve (hA : 0 ≤ A)
    (h : ∀ P v j i, W P (j,i) ≠ 0 → Q j i v ≠ 0 →
      0 < J P v ∧ ∑ i, W P i^2 ≤ A*π*J P v)
    {f : Site L → ℝ} (hp : ∀ v, 0 ≤ f v)
    (hb : ∀ j, Flux.tally f Q j ≤ B) :
    bill (fun P v => f v/(π*J P v)) 𝑼 ≤
      2/𝑉*(A*(B*∑ y, ∑ j, ‖T y j‖^2)) := by
  have hv := volume_pos L
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left (Flux.weighted Q T hb) hA)) (by positivity)
  simp only [mul_sum (s:=univ (α:=Site L))]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  rw [div_eq_mul_inv,mul_assoc,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (pay hA (T:=T) (h P v)) (hp v)

theorem sheets (he : 0 ≤ e) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q)
    (P v : Site L) (j : I) (i : H) (hw : W P (j,i) ≠ 0) (hq : Q j i v ≠ 0) :
    0 < 𝑱 P ∧ ∑ i, W P i^2 ≤ ((1+e)*A)*π*𝑱 P := by
  obtain ⟨_,_,_,h,hh⟩ := hQ.arc s hw hq
  exact ⟨s.angle.trans_le (h.2.2.2.2.2.trans_eq hh),
    hW.cost s hA he (by linarith only [mul_nonneg he s.angle.le]) P⟩

theorem leading (hw : 0 < w) (hw' : w ≤ 1) (he : 0 ≤ e) (hA : 0 ≤ A)
    (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q)
    (hb : ∀ j, Flux.tally (fun _ => 1) Q j ≤ B) :
    bill (principal α e σ w) 𝑼 ≤
    2/𝑉*(((1+e)*A)*((log (1/w)*B)*∑ y, ∑ j, ‖T y j‖^2)) := by
  refine reserve (J:=fun P _ => 𝑱 P) (f:=fun _ => log (1/w))
    (by positivity) (sheets he hA s hW hQ) (fun _ => log_nonneg ((one_le_div hw).mpr hw')) ?_
  intro j
  simpa only [Flux.tally,one_mul,←mul_sum] using
    mul_le_mul_of_nonneg_left (hb j) (log_nonneg ((one_le_div hw).mpr hw'))

end Lime
end Moat
