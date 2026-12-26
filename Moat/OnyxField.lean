module

public import Moat.MapleBridge
public import Moat.OliveFull
public import Moat.LocalParseval

/-! # The unlabelled low-frequency field and its exact Fourier expansion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Onyx
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
open Moat.Receiver Moat.Mirror Moat.Sieve
variable {L N : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I] {i : I}
    {x y z k l p q : Site L} {r t s θ α d a b R D : ℝ} {Z Y W : Finset (Site L)}
    {f g σ : Site L → ℝ} {o : Bool} {ψ : Wave (Site L)}
    {T : Mirror.Test I L} {V : Site L → Bool × Label L → Op I (Site L)}
local notation "𝑉" => volume L
local notation "𝒘" => record I d ψ
local notation "𝛘" => Screen.χ W s
local notation "𝒫" => Axial.clip Z θ t
local notation "𝑿" => Wave (Space I (Site L))


def legs (I : Type) [Fintype I] (d : ℝ) (f : Site L → ℝ) (ψ : Wave (Site L))
    (x : Site L) :=
  record I d (Moat.lower (packet f x) ψ)

def signal (d : ℝ) (f σ : Site L → ℝ) (T : Mirror.Test I L)
    (ψ : Wave (Site L)) (x : Site L) :=
  filterTest σ T x (legs I d f ψ x)

def lift (I : Type) [Fintype I] (d : ℝ) (f : Site L → ℝ) (ψ : Wave (Site L))
    (k : Site L) :=
  (f k:ℂ) • record I d (mode k ψ)

theorem synthesis (I : Type) [Fintype I] (d : ℝ) (f : Site L → ℝ) (ψ : Wave (Site L)) :
    legs I d f ψ = Lens.synthesize (Onyx.lift I d f ψ) := by
  funext x
  simp only [legs,Lens.synthesize,Onyx.lift,packet_apply,smul_smul,map_sum,map_smul,
    mul_comm (plane _ _)]

omit [Nonempty I] in
theorem pass (d : ℝ) (f σ : Site L → ℝ) (T : Mirror.Test I L) (ψ : Wave (Site L))
    (k : Site L) :
    fourier (signal d f σ T ψ) k =
    ∑ p, (L:ℂ)⁻¹ • ((σ (k-p):ℂ) • fourier
      (fun x => T x (Onyx.lift I d f ψ p)) (k-p)) := by
  unfold signal
  simp only [synthesis,Lens.fourier_apply]
  apply sum_congr rfl
  intro p _
  simp_rw [filter_apply,hat_smooth]

omit [Nonempty I] in
theorem support {d : ℝ} (h : fourier (signal d f σ T ψ) k ≠ 0) :
    ∃ p : Site L, f p ≠ 0 ∧ σ (k-p) ≠ 0 := by
  rw [pass] at h
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p,fun he => hp (by simp [Onyx.lift,he,fourier]),
    fun he => hp (by simp [he])⟩

theorem window (I : Type) [Fintype I] (d : ℝ) (f g : Site L → ℝ) (ψ : Wave (Site L)) :
    Sieve.smooth g (legs I d f ψ) = legs I d (fun k => f k*g k) ψ := by
  have he (k) : fourier (Sieve.smooth g (legs I d f ψ)) k =
      fourier (legs I d (fun k => f k*g k) ψ) k := by
    rw [hat_smooth,synthesis,synthesis,Lens.inversion,Lens.inversion]
    simp only [Onyx.lift,Complex.ofReal_mul,smul_smul,mul_comm (g k:ℂ)]
  funext x
  conv => lhs; rw [←Moat.synthesis (Sieve.smooth g (legs I d f ψ)) x]
  simp_rw [he]
  exact Moat.synthesis ..

theorem mass (I : Type) [Fintype I] [Nonempty I] (hd : 1 < d) (f : Site L → ℝ)
    (ψ : Wave (Site L)) : ∑ x, ‖legs I d f ψ x‖^2 = Spectral.mass ψ f := by
  simp only [legs,preserve I hd,packet_mass]

theorem cap_bound (I : Type) [Fintype I] [Nonempty I] (hd : 1 < d)
    (hψ : State .hard N ψ) (θ t : ℝ) (o : Bool) :
    ∑ x, ‖legs I d (cap θ t o) ψ x‖^2 ≤ (N:ℝ) := by
  rw [mass I hd,←mode_mass hψ]
  exact sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (cap_unit θ t o k).1 (cap_unit θ t o k).2)

end Onyx
end Moat
