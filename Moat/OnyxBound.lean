module

public import Moat.OnyxPort
public import Moat.TariffMove

/-! # Recovering the Fourier amplitude for either axis with an explicit error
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


theorem bound (hd : 1 < d) (hψ : State .hard N ψ) (hZ : Frame r Z)
    (hW : Admissible s W) (hs : 0 < s)
    (hT : ∀ y v, ‖T y v‖ ≤ ‖v‖) (hc : commutes d i T)
    (a θ t : ℝ) (V : Site L → Bool × Label L → Op I (Site L)) (o : Bool) :
    err d a θ t Z 𝛘 T V ψ o ≤
    2*Olive.distance d a i (Axial.clip Z θ t) (filterTest 𝛘 T) V ψ +
      8*(10^19*(s/r))*(N:ℝ) := by
  have hr := hZ.1
  exact (Maple.bridge hZ hW hs hT (legs I d (cap θ t o) ψ) (line d a V ψ o)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (transfer hd hc a θ t Z V 𝛘 ψ o) (by norm_num))
      (mul_le_mul_of_nonneg_left (cap_bound I hd hψ θ t o) (by positivity)))

omit [Nonempty I] in
theorem geometry (hθ : 0 < θ) (hw : ∀ k, R < gap k 0 → σ k = 0)
    (hk : fourier (carrier d θ t σ T ψ o) k ≠ 0) :
    height k ≤ t+2*R ∧ Shear.jac o k ≤ 2*θ+2*R := by
  obtain ⟨p,hp,hq⟩ := support hk
  obtain ⟨h₁,h₂⟩ := cap_live hθ hp
  have he : gap (k-p) 0 ≤ R := le_of_not_gt fun hh => hq (hw _ hh)
  have hh := gap_shift (k-p) 0 p
  rw [sub_add_cancel,zero_add] at hh
  have hd : |Tariff.band k-Tariff.band p| ≤ 2*R :=
    (Tariff.shift k p).trans (hh.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  change |Tariff.band p| ≤ t at h₁
  change |Tariff.band k| ≤ _ ∧ _
  exact ⟨by linarith only [abs_sub_abs_le_abs_sub (Tariff.band k) (Tariff.band p),hd,h₁],
    by linarith only [(Shear.perturb o p k).1,h₂,hh,he]⟩

theorem mass_bound (hd : 1 < d) (hψ : State .hard N ψ)
    (hT : ∀ y v, ‖T y v‖ ≤ ‖v‖) (hσ : Sieve.Bounded σ) (θ t : ℝ) (o : Bool) :
    ∑ k, ‖fourier (carrier d θ t σ T ψ o) k‖^2 ≤ 4000000^2*(N:ℝ) := by
  rw [parseval]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_bound I hd hψ θ t o) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hh := Sieve.filter_bound (b:=1) hσ (fun y v => (hT y v).trans_eq (one_mul _).symm)
    x (legs I d (cap θ t o) ψ x)
  rw [mul_one] at hh
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

end Onyx
end Moat
