module

public import Moat.AxialThin

/-! # Removing the label sums from the cost of the three lists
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

open Moat.Receiver
variable {N : ℕ} {ψ : Wave (Site L)} {F : Bool → J → Site L → ℝ}
theorem parts_mass (h : Frame r Z) (e : Bool → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ k, Spectral.mass ψ (parts Z e k) = ∑ o, Spectral.mass ψ (e o) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  change ∑ j, Spectral.mass ψ (list Z (e o) j) = _
  rw [sum_mass]
  simp only [list_sq h,Spectral.mass]

theorem clip_mass (h : Frame r Z) (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4)
    (ht : t ≤ 1/4) (ψ : Wave (Site L)) :
    ∑ k, Spectral.mass ψ (clip Z θ t k) = Spectral.mass ψ (core θ t) := by
  rw [show clip Z θ t = parts Z (cap θ t) from rfl,parts_mass h,sum_mass]
  simp only [core_sq hθ hθ' ht,Spectral.mass]

theorem shell_sum (hu : t ≤ u) (ht : 0 < t) (β θ : ℝ) (ψ : Wave (Site L)) :
    ∑ o, Spectral.mass ψ (scarf θ t u β o) ≤
      2*β^2*(kinetic ψ/t^2) := by
  let S := (shell L t)ᶜ
  refine (sum_mass_le ψ _ (S:=S) (A:=2*β^2) ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (occ_tail ψ ht (fun _ hk => mem_compl.mp hk)) (by positivity))
  · intro o k hk
    have hv : k ∈ shell L t := by simpa [S] using hk
    simp [scarf,cap,cut,hv,shell_mono L hu hv]
  intro k
  have he (o : Bool) : (scarf θ t u β o k)^2 ≤ β^2 := by
    have hi := cap_unit (L:=L) θ u o k
    have hj := cap_unit (L:=L) θ t o k
    have hs : |cap θ u o k-cap θ t o k| ≤ 1 := by rw [abs_le];constructor <;> linarith
    rw [scarf,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2)
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (he _) (he _)

theorem list_total (h : State .hard N ψ) (hf : ∀ o k, ∑ j, (F o j k)^2 ≤ A/2) :
    ∑ j, Spectral.mass ψ (bothAxes F j) ≤ A*N := by
  have he (o : Bool) : ∑ j, Spectral.mass ψ (F o j) ≤ A/2*N := by
    rw [sum_mass,←mode_mass h,mul_sum]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hf _ _) (sq_nonneg _)
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  exact (add_le_add (he true) (he false)).trans_eq (by ring)

theorem tariff (h : 2*(R+16*s) ≤ b*r) (B α w : ℝ) (μ f : Site L → ℝ) :
    Narrow (b*r) (bothAxes (Tariff.high α B w (disk L R) (disk L (R+16*s)) μ f)) := by
  rintro ⟨o,j⟩
  refine ⟨-j,fun k hk => ?_⟩
  unfold bothAxes Tariff.high Sill.pay at hk
  exact (Sill.reach hk).2.2.trans h

end Axial
end Moat
