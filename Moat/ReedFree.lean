module

public import Moat.ReedSwap

/-! # An actual free family for each sublist of the angular record
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Reed
open Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Aperture Moat.Cloud Moat.Across Moat.Spectral Moat.Pane
variable {Z Y W : Finset (Site L)} {s ε b a τ β h m w u : ℝ}
    {f g p₀ χ : Site L → ℝ} {N n : ℕ} {ψ : Wave (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i j l : I}
    {U : J → Site L → ℝ}
open Moat.Mirror Moat.Dual Moat.Record Moat.Receiver Moat.Localized
variable {T : Mirror.Test I L} {T₀ : Bool → Mirror.Test I L}
    {Q : Site L → Site L → ℝ} {y : Site L} {c : ℝ}
theorem free (hd : 1 < d) (hc : 0 < c) (l : I)
    (hi : ∀ y, idle d (T y)) (hb : ∀ y v, ∑ k, ‖put d l (Q k) T y v‖^2 ≤ c^2*‖v‖^2) :
    Free (family d l c Q T) := by
  constructor
  · intro y v
    simp only [family,Fintype.sum_unique,one_mul,Screen.divided,LinearMap.smul_apply,norm_smul,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,mul_pow,←mul_sum,inv_pow]
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _)
      (compress_bound hd (put d l (Q k) T y) v) 2)).trans ?_
    simpa only [enter,Lift.isometry (ortho₂ I _ hd)] using hb y (enter I d v)
  intro y _ k z v
  have h₁ := Mirror.clean (T:=put d l (Q k) T) hd
    (fun x => (conceal d l _).raise.comp (hi x))
  simp only [family,Screen.divided,LinearMap.smul_apply,map_smul]
  exact congrArg ((c:ℂ)⁻¹ • ·) (h₁ y z v)

def contains (Q : Site L → Site L → ℝ) (U : J → Site L → ℝ) :=
  ∃ e : Site L ↪ J, ∀ k, U (e k) = Q k

omit [Nonempty I] in
theorem included (h : contains Q U) (d : ℝ) (l : I) (y : Site L) :
    Guard.Included (port d l Q y) (port d l U y) := by
  obtain ⟨e,he⟩ := h
  intro v
  have hh : ∀ k, port d l U y (e k) = port d l Q y k :=
    fun k => by rw [port,port,he]
  have h₀ := sum_le_sum_of_subset_of_nonneg (f := fun k => ‖lower (port d l U y k) v‖^2)
    (subset_univ (univ.image e)) (fun _ _ _ => sq_nonneg _)
  rw [sum_image e.injective.injOn] at h₀
  simp_rw [hh] at h₀
  exact h₀

def arm (d β b : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) (T : Mirror.Test I L) (y : Site L) :=
  Escort.handle d β b i j l W f g U ha y ∘ₗ T y

omit [Nonempty I] in
theorem arm_idle (d β b : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) (hi : ∀ y, idle d (T y)) (y : Site L) :
    idle d (arm d β b i j l W f g U ha T y) := by
  refine idle.comp ?_ (hi y)
  intro z hz v
  exact Escort.arm_down ha (hz _ _) (Escort.reserve_out (fun _ => hz _ _)
    (fun _ => hz _ _) β b W) v

end Reed
end Moat
