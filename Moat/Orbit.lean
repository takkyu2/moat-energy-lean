module

public import Moat.TrioShell
public import Moat.MirrorBound
public import Moat.LensCharges

/-! # The physical pair signal after transferring a leg to the independent channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}


def direction (I : Type) [Fintype I] (r : ℝ) (k : Site L) :=
  freeMode I r (fun y => conj (plane k y))

def source (I : Type) [Fintype I] (r : ℝ) (B : Site L → ℝ) (ψ : Wave (Site L)) (k : Site L) :=
  (B k:ℂ) • record I r (mode k ψ)

def line (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ψ : Wave (Site L)) (k q : Site L) :=
  ∑ i, U (k+q) i * Spectral.atom ψ (tag r (fun x => T x i)) k q

def beam (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ψ : Wave (Site L)) (P : Site L) := field U T P (record I r ψ)

def outgoing (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (B : Site L → ℝ) (ψ : Wave (Site L)) (k : Site L) :=
  ∑ q, raise (direction I r q) ((B q:ℂ) • beam r U T ψ (k+q))

omit [Nonempty I] in
theorem grammar (I : Type) [Fintype I] (hr : 1 < r) (p q : Site L) :
    overlap (direction I r p) (direction I r q) = if p = q then (r:ℂ) else 0 := by
  rw [direction,direction,free_gram I hr]
  simp only [overlap,starRingEnd_self_apply,mul_comm (conj _),plane_orth',mul_ite,mul_one,
    mul_zero,eq_comm (a:=q)]

theorem incoming (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r)
    (q : Site L) (ψ : Wave (Site L)) :
    lower (direction I r q) (record I r ψ) = record I r (mode q ψ) :=
  free_lower I hr _ _

omit [Nonempty I] in
theorem symmetric (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ψ : Wave (Site L)) (k q : Site L) :
    line r U T ψ k q = line r U T ψ q k := by
  simp only [line,add_comm k q,atom_comm ψ _ k q]

omit [Nonempty I] in
theorem spectrum (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (ψ : Wave (Site L)) (k q : Site L) :
    line r U T ψ k q = (⟪beam r U T ψ (k+q),
      (L:ℂ)⁻¹ • record I r (mode q (mode k ψ))⟫_ℂ).re := by
  simp only [line,Mirror.pair,leg,map_smul,inner_smul_right,Localized.product_plane,
    div_eq_mul_inv,beam,field_apply,fourier,sum_inner,inner_smul_left,Complex.re_sum,
    starRingEnd_self_apply,Complex.conj_ofReal,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [←Complex.re_ofReal_mul]
    congr 1
    ring

theorem output (hr : 1 < r) (U : Site L → J → ℝ) (T : Site L → J → Mirror.Op I (Site L))
    (B : Site L → ℝ) (ψ : Wave (Site L)) (k : Site L) :
    ∑ q, B q * line r U T ψ k q =
      (⟪outgoing r U T B ψ k,(L:ℂ)⁻¹ • record I r (mode k ψ)⟫_ℂ).re := by
  simp only [spectrum,outgoing,sum_inner,raise_adj,map_smul,incoming I hr,inner_smul_left,
    Complex.conj_ofReal,Complex.re_sum,Complex.re_ofReal_mul]

theorem pass (hr : 1 < r) (ht : ∀ y i, idle r (T y i)) (U : Site L → J → ℝ)
    (ψ : Wave (Site L)) (P q : Site L) :
    lower (direction I r q) (beam r U T ψ P) = beam r U T (mode q ψ) P := by
  simp only [beam,field_apply,fourier,map_sum,map_smul,direction,Mirror.commute hr (ht _ _)]
  rfl

theorem swapped (hr : 1 < r) (ht : ∀ y i, idle r (T y i)) (U : Site L → J → ℝ)
    (B : Site L → ℝ) (ψ : Wave (Site L)) (k q p : Site L) :
    ⟪lower (direction I r p) ((B q:ℂ) • beam r U T ψ (k+q)),
      lower (direction I r q) ((B p:ℂ) • beam r U T ψ (k+p))⟫_ℂ =
    ⟪field U T (k+q) (source I r B ψ p),field U T (k+p) (source I r B ψ q)⟫_ℂ := by
  rw [map_smul,map_smul,pass hr ht,pass hr ht]
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,source,beam]
  rw [mul_left_comm]

theorem source_norm (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r) (B : Site L → ℝ)
    (ψ : Wave (Site L)) : ∑ q, ‖source I r B ψ q‖^2 = Spectral.mass ψ B := by
  simp only [source,norm_smul,preserve I hr,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Spectral.mass]

end Orbit
end Moat
