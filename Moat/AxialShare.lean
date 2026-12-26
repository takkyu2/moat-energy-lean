module

public import Moat.AxialCapture
public import Moat.CrestChoose

/-! # The tip mask captures the two end intervals in the cosine coordinate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

theorem cap_unit (θ t : ℝ) (o : Bool) : Across.UnitMask (cap (L:=L) θ t o) :=
  (tip_unit θ o).cut

theorem cap_disjoint (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (k : Site L) : cap θ t true k = 0 ∨ cap θ t false k = 0 := by
  by_contra! h
  have hi := separate hθ hθ' ht h.2 h.1
  rw [gap_zero] at hi
  linarith

theorem core_unit (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4) :
    Across.UnitMask (core (L:=L) θ t) := by
  intro k
  rw [core,Fintype.sum_bool]
  rcases cap_disjoint hθ hθ' ht k with he|he
  · rw [he,zero_add]
    exact cap_unit _ _ _ _
  rw [he,add_zero]
  exact cap_unit _ _ _ _

theorem core_sq (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (k : Site L) : ∑ o, cap θ t o k ^ 2 = core θ t k ^ 2 := by
  rw [core,Fintype.sum_bool,Fintype.sum_bool]
  rcases cap_disjoint hθ hθ' ht k with he|he <;> simp [he]

theorem includes {δ : ℝ} (hd : 0 < δ) (ht : t ≤ δ^2)
    (hk : k ∈ edges L (16*δ^2) t) : 1 ≤ core (10*δ) t k := by
  have hs := edges_subset L _ _ hk
  have hx := abs_le.mp (Thin.equation (mem_shell.mp hs))
  have he (x : ZMod L) (hc : 1-Chords.c x ≤ 33*δ^2) : |Chords.s x| ≤ 10*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [cs x,hc,sq_nonneg (1-Chords.c x),sq_nonneg δ]
  rw [core,Fintype.sum_bool,cap,cap,cut,cut,ite_eq_left hs,ite_eq_left hs]
  rcases mem_union.mp hk with hi|hi
  · have hu : |Chords.c k.1-0| ≤ 2*(16*δ^2) := (mem_filter.mp hi).2
    have hj : jac false k ≤ 10*δ := he k.2 (by linarith only [ht,hx,abs_le.mp hu])
    rw [tip_core (by positivity) hj]
    exact le_add_of_nonneg_left (tip_unit ..).1
  have hu : |Chords.c k.1-1| ≤ 2*(16*δ^2) := (mem_filter.mp hi).2
  have hj : jac true k ≤ 10*δ := he k.1 (by linarith only [abs_le.mp hu,sq_nonneg δ])
  rw [tip_core (by positivity) hj]
  exact le_add_of_nonneg_right (tip_unit ..).1

theorem covers {δ : ℝ} (hd : 0 < δ) (ht : t ≤ δ^2) (ψ : Wave (Site L)) :
    occ ψ (edges L (16*δ^2) t) ≤ Spectral.mass ψ (core (10*δ) t) := by
  simpa using sum_mass_ge (A:=1) (S:=edges L (16*δ^2) t) ψ
    (fun _ : Unit => core (10*δ) t)
    (fun k hk => by simpa using one_le_pow₀ (includes hd ht hk) (n:=2))

end Axial
end Moat
