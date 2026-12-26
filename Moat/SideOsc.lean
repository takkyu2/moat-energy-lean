module

public import Moat.SideShift
public import Moat.VectorRadial

/-! # Cancellation on the full torus and annular change of the residual pair observable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}

variable {M : Family L (CenterIndex d) (CenterIndex d)}


def residual (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ : ℝ) (Z : Finset (Site L)) :=
  bundle ψ M (formMask L σ d - smear Z (liftedMask L σ d))

theorem smooth_lift (Z : Finset (Site L)) (σ d : ℝ) (i j : CenterIndex d) :
    smear Z (liftedMask L σ d) i j =
      lifted Z (Chords.extend (rate d (point i) (point j)) (formMask L σ d i j)) := by
  rw [lifted_smooth]
  rfl

theorem residual_sym (ψ : Wave (Site L)) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ : ℝ) (Z : Finset (Site L)) : Symmetric (residual ψ M σ Z) := by
  intro k q
  unfold residual bundle
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply,smooth_lift]
  rw [lifted_sym Z _ k q,atom_comm _ _ k q]
  simp only [formMask,pattern,add_comm]

theorem form_rect (ψ : Wave (Site L)) (M : Tag L) (σ d u v : ℝ) (S : Finset (Site L)) :
    rect (paired ψ M (pattern σ d u v)) S S =
      rect (paired ψ M (rank (panel σ d u) (panel σ d v))) S S := by
  have he : (∑ k ∈ S, ∑ q ∈ S, panel σ d u q * panel σ d v k * Spectral.atom ψ M k q) =
      ∑ k ∈ S, ∑ q ∈ S, panel σ d u k * panel σ d v q * Spectral.atom ψ M k q := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [atom_comm]
  simp only [rect,paired,pattern,rank,div_mul_eq_mul_div,add_mul,←sum_div,sum_add_distrib]
  rw [he];ring


theorem residual_full (hψ : State .hard N ψ) (M : Family L (CenterIndex d) (CenterIndex d))
    (σ : ℝ) (Z : Finset (Site L)) :
    rect (residual ψ M σ Z) univ univ =
      rect (model ψ M (panels σ) (panels σ)) univ univ := by
  unfold residual
  rw [rect_bundle_sub,rect_bundle,rect_bundle]
  simp only [smooth_lift,lifted_kill hψ.fits,sum_const_zero,sub_zero]
  change _ = rect (bundle ψ M (tensor (panels σ) (panels σ))) univ univ
  rw [rect_bundle]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => form_rect ..

theorem Charged.step {K : Square L} (hc : Charged K ψ (shell L (4*t)) a)
    (hk : Symmetric K) (ha : 0 ≤ a) (ht : 0 < t) :
    |level K (4*t) - level K t| ≤ 2*a*(√(kinetic ψ)/t) := by
  have hs := shell_mono L (by linarith : t ≤ 4*t)
  have hh : shell L (4*t) \ shell L t ⊆ shell L (4*t) := sdiff_subset
  have he := occ_tail ψ ht (S := shell L (4*t) \ shell L t)
    (fun _ h => (mem_sdiff.mp h).2)
  have hv := sqrt_le_sqrt he
  rw [sqrt_div (kinetic_nonneg _),sqrt_sq ht.le] at hv
  rw [level,level,rect_diff K hs,hk.transpose (shell L t)]
  refine (abs_add_le ..).trans ((add_le_add (hc _ _ hh (subset_refl _)) (hc _ _ hh hs)).trans ?_)
  rw [←two_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end Side
end Moat
