module

public import Moat.BathSource
public import Moat.BathHard

/-! # Canonical trial bounds for displaced finite polynomials, including hard core
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bath
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {L N M : ℕ} [NeZero L] {u : Repulsion} {n μ U : ℝ}
    {ψ φ : Wave (Site L)}


def physical (f : X → Y → ℂ) (m : X → ℂ) :=
  shift (fun i => lower (f i)) m

omit [Fintype X] in
theorem physical_apply (f : X → Y → ℂ) (m : X → ℂ) (x : X) (χ : Wave Y) :
    physical f m x χ = lower (f x) χ + m x • χ := rfl

variable {f : Site L → Y → ℂ} {m : Site L → ℂ} {χ : Wave Y}

theorem trial_finite (hp : 0 < U) (hn : 0 < n) (hn' : n < 1)
    (hf : Lift.Ortho f) (hχ : ‖χ‖ = 1) (hd : n * volume L ≤ total (physical f m) χ) :
    volume L * reduced (.finite U hp) n ≤ motion (physical f m) χ +
      (U/2)*double (physical f m) χ + 100*total (physical f m) χ/L := by
  have h := supports (.finite U hp) L hn hn'
  have he := displaced m χ (finite_estimate hp h) hf
  rw [hχ,one_pow,mul_one,zero_mul,add_zero,offset,floorCost,target] at he
  unfold physical at hd ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hd h.1]

theorem trial_hard (hn : 0 < n) (hn' : n < 1) (hf : Lift.Ortho f) (hχ : ‖χ‖ = 1)
    (hd : n * volume L + double (physical f m) χ ≤ total (physical f m) χ)
    {t : ℝ} (ht : 0 < t) :
    volume L * reduced .hard n ≤ motion (physical f m) χ + curvature (physical f m) χ/t +
      (9+t)*double (physical f m) χ + 100*total (physical f m) χ/L := by
  have h := supports .hard L hn hn'
  have he := displaced m χ (hard_estimate h ht) hf
  rw [hχ,one_pow,mul_one,offset,floorCost,target] at he
  unfold physical at hd ⊢
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hd h.1]

omit [Fintype Y] in
theorem curvature_le (a : Site L → Module.End ℂ (Wave Y)) (χ : Wave Y) :
    curvature a χ ≤ 9*motion a χ :=
  stencil_l2 (stencil (fun i => a i χ))

theorem trial (u : Repulsion) (hn : 0 < n) (hn' : n < 1) (hf : Lift.Ortho f) (hχ : ‖χ‖ = 1)
    (hd : n * volume L + double (physical f m) χ ≤ total (physical f m) χ)
    {t : ℝ} (ht : 0 < t) :
    volume L * reduced u n ≤ (1+9/t)*motion (physical f m) χ +
      (9+t)*double (physical f m) χ + 100*total (physical f m) χ/L := by
  refine (mul_le_mul_of_nonneg_left (reduced_le_hard u hn hn') (volume_pos L).le).trans
    ((trial_hard hn hn' hf hχ hd ht).trans ?_)
  have he := div_le_div_of_nonneg_right (curvature_le (physical f m) χ) ht.le
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end Bath
end Moat
