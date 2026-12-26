module

public import Moat.AloeSource
public import Moat.CactusResult

/-! # Removing the contact shell without losing a logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bramble
open Moat.Lime Moat.Chords Moat.PairLog Moat.Shear Moat.Compass
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D A b ρ : ℝ}
    {E I H : Type} [Fintype I] [Fintype H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : Site L → Site L → E} {m J g : Site L → Site L → ℝ}
    {W : Site L → I × H → ℝ} {Q : I → H → Site L → ℝ} {T : Skein.Input L I E}
local notation "𝑉" => volume L
local notation "𝜂" => (e*α/10^9)
local notation "𝑼" => Flux.source (Flux.collapse W Q) T
local notation "𝑱" => jacobian α 𝜂 σ

variable {Ω : Site L → Prop} {G X Y : ℝ}

local notation "𝑮" => Lime.envelope α e σ w
local notation "𝑹" => Lime.principal α e σ w
omit [NeZero L] in
theorem weight (hw : 0 < w) (hσ : 0 < σ) (hα : 0 < α) (hα' : α ≤ 1)
    (v : Site L) : π ≤ Lime.charge α σ w v := by
  obtain ⟨ht,ht'⟩ := transverseMin_pos hα hα' v
  have h₁ := log_nonneg ((one_le_div ht).mpr ht')
  have h₂ := log_nonneg ((one_le_div (radius_pos hσ v)).mpr (le_max_right w _))
  have h₃ : 1 ≤ loss (transverseMin α v) w (PairLog.radius σ v) := by
    unfold loss
    linarith only [h₁,h₂]
  exact le_trans (le_mul_of_one_le_right pi_pos.le (by norm_num : (1:ℝ) ≤ 10^70))
    (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (tax_one hw v) h₃))

theorem outer (hw : 0 < w) (hσ : 0 < σ) (hα' : α ≤ 1)
    (he : 0 ≤ e) (hA : 0 ≤ A) (s : Compass.Grid L α 𝜂 t ρ σ)
    (hW : Sheets α 𝜂 t A W) (hQ : Reads α 𝜂 t b W Q)
    (ho : ∀ j, Flux.tally (outside Ω (Lime.charge α σ w)) Q j ≤ B) :
    bill (tail Ω (fun _ _ => 1)) 𝑼 ≤ pool ((1+e)*A) B T := by
  have h₀ := sheets he hA s hW hQ
  have hh : ∀ P v j i, W P (j,i) ≠ 0 → Q j i v ≠ 0 →
      0 < (1:ℝ) ∧ ∑ i, W P i^2 ≤ ((1+e)*A)*π*1 := by
    intro P v j i hu hq
    exact ⟨one_pos,(h₀ P v j i hu hq).2.trans
      (mul_le_mul_of_nonneg_left (jacobian_le ..) (by positivity))⟩
  have hp (v : Site L) : 0 ≤ outside Ω (Lime.charge α σ w) v := by
    unfold outside
    split
    · exact le_rfl
    exact pi_pos.le.trans (weight hw hσ s.angle hα' v)
  refine le_trans ?_ (reserve (J:=fun _ _ => 1) (by positivity) hh hp ho)
  refine bill_le fun P v _ => ?_
  unfold tail outside
  split
  · simp
  rw [mul_one]
  exact (one_le_div pi_pos).mpr (weight hw hσ s.angle hα' v)

end Bramble
end Moat
