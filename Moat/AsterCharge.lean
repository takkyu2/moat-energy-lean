module

public import Moat.AsterMove
public import Moat.AsterErrors

/-! # Explicit charge for one displacement and for the difference from its scalar response
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Axial Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)}
local notation "𝑭" => Mirror.fee (Fin 9) a
local notation "𝑻" => Axial.clip Z θ t

theorem take_area (hr : Frame r Z) (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (z : 𝑲) :
    (∑ j, area (take S Z b θ o z j)) ≤ (S.card:ℝ) := by
  unfold area
  rw [sum_comm,←one_mul (S.card:ℝ)]
  exact bounded_sum _ (fun k hk => by simp [take_out hk]) (take_sq hr S b θ o z)

theorem full (ha : 1 < a) (hψ : State .hard N ψ) (hr : Frame r Z)
    (S : Finset 𝑲) (b θ : ℝ) (o : Bool) (z : 𝑲) :
    Sedge.charge a ψ (take S Z b θ o z) ≤ 3*𝑭*S.card+2*N := by
  have hf := Mirror.fee_pos (Fin 9) ha
  refine add_le_add (mul_le_mul_of_nonneg_left (take_area hr S b θ o z)
    (mul_nonneg (by norm_num) hf.le)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (sum_mass_le ψ _ (S:=S) (fun j _ hk => take_out hk _ _ _ _ _ j) (take_sq hr S b θ o z)).trans
    ((one_mul _).trans_le (occ_le hψ _))

theorem cap_sq (hr : Frame r Z) (θ t : ℝ) (o : Bool) (k : 𝑲) :
    ∑ j, Axial.clip Z θ t (o,j) k ^ 2 ≤ 1 := by
  change (∑ j, Axial.list Z (Axial.cap θ t o) j k ^ 2) ≤ 1
  rw [list_sq hr]
  exact (Screen.unit_sq (cap_unit _ _ _ _).1 (cap_unit _ _ _ _).2).trans
    (cap_unit _ _ _ _).2

theorem compare (ha : 1 < a) (hψ : State .hard N ψ) (hr : Frame r Z)
    (hb : 0 < b) (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (ht : 0 < t)
    (he : 0 ≤ e) (he' : 40*e ≤ θ) (hd : d ≤ e^2)
    (hz : gap z 0 ≤ h) (hh : h ≤ θ/8) (o : Bool) :
    let U := edges L (16*e^2) d
    Sedge.charge a ψ (error U Z b θ t o z) ≤
      3*𝑭*(2*U.card + 2*∑ j, area (𝑻 j)) +
      2*(defect e b h r*N + 4*occ ψ (univ \ U) + 4*(kinetic ψ/t^2)) := by
  intro U
  let F (j : 𝑱) := 𝑻 (o,j)
  have h₁ : (∑ j, area (F j)) ≤ ∑ j, area (𝑻 j) := by
    conv_rhs => rw [Fintype.sum_prod_type]
    exact single_le_sum (f:=fun i => ∑ j, area (𝑻 (i,j)))
      (fun i _ => sum_nonneg fun _ _ => area_nonneg _) (mem_univ o)
  have hf := Mirror.fee_pos (Fin 9) ha
  have hg := gain_unit b o z
  have hg₂ := (Screen.unit_sq hg.1 hg.2).trans hg.2
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hf.le))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · exact (delta_area (take_sq hr U b θ o z) (fun j _ hk => take_out hk _ _ _ _ _ j)
      hg₂ F).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
  have h₀ := (gap_nonneg _ _).trans hz
  have h₀' := hr.1
  exact mass_le hψ ht
    (delta_sq (take_sq hr U b θ o z) (F:=F) (cap_sq hr θ t o) hg₂)
    (fun _ hl ht' => row hr hb hθ hθ' he he' hd hl ht' hz hh o)
    (by unfold defect; positivity)

end Aster
end Moat
