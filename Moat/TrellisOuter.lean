module

public import Moat.TrellisMove

/-! # Cancellation of the change in the inner square by the exterior shells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J} {u τ T K ρ : ℝ} {j m n : ℕ}


open Moat.Patchwork

variable (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hp : 0 ≤ D) (hD : Patchwork.weight α C B ≤ D^2)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (hh : 0 < h) (hl : 1 ≤ h*L)

theorem raw_sym (U : Site L → J → ℝ) (M : Family L Unit J) (ψ : Wave (Site L)) :
    Spectral.Symmetric (bundle ψ M (Lens.raw U)) := by
  intro k q
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Lens.raw,Lens.raw,add_comm k q,atom_comm _ _ k q]

theorem placed_sym (α C u : ℝ) (F : Site L → Site L → J → ℝ) (n : ℕ)
    (M : Family L Unit J) (ψ : Wave (Site L)) :
    Spectral.Symmetric (bundle ψ M (placed α C u F n)) := raw_sym _ _ _

theorem raw_kill (hψ : State .hard N ψ) (M : Family L Unit J) (U : Site L → J → ℝ) :
    rect (bundle ψ M (Lens.raw U)) univ univ = 0 := by
  rw [rect_bundle]
  refine sum_eq_zero fun _ _ => sum_eq_zero fun i _ => ?_
  exact kill_bill hψ.fits _ (fun p => U p i)

include hw hs hp hD hm hE hh hl

theorem change_inner (hψ : State .hard N ψ) (hn : bound N ψ h E)
    (hu : h ≤ u) (hu' : u ≤ 1/20) (ht : u ≤ t) (hu₀ : 14*u ≤ t) (hm₀ : 3 ≤ 4^m*t) :
    |level (bundle ψ M (placed α C u F 8 - target α C h F)) t| ≤
      8 * rate L α D E u * (√m * √(kinetic ψ)) := by
  have hv := hh.trans_le hu
  have ht₁ := hv.trans_le ht
  have hi (j : ℕ) (_ : j ≤ m) :
      Side.Charged (bundle ψ M (placed α C u F 8 - target α C h F)) ψ (shell L (4^j*t))
        (rate L α D E u*(4^j*t)) := by
    have hj : t ≤ 4^j*t := le_mul_of_one_le_left ht₁.le (one_le_pow₀ (by norm_num))
    exact local_change hw hs hp hD hψ hm hE hn hh hl hu hu' (ht.trans hj) (hu₀.trans hj)
  have hx := Glide.series ht₁ (rate_pos L α hp hE hv.le)
    (gap_sym (placed_sym α C u F 8 M ψ) (target_sym α C h F M ψ)) hi
  rwa [Spectral.level,shell_full L hm₀,rect_bundle_sub,placed,raw_kill hψ,kill hψ,
    sub_self,zero_sub,abs_neg] at hx

include hψ hn

theorem change_far (hu : h ≤ u) (ha : u ≤ a) (ha' : a ≤ 1/20)
    (hat : a ≤ t) (hu₀ : 14*u ≤ t) :
    Side.Charged (bundle ψ M (placed α C u F 8 - target α C a F))
      ψ (shell L t) (rate L α D E a*t) := by
  have he := shifted hw hs hp hD hψ hm hE hn hh hl hu (ha.trans ha') (ha.trans hat) hu₀
  have hu₁ := hh.trans_le hu
  have ha₀ := hu₁.trans_le ha
  have ht := ha₀.trans_le hat
  have hn₁ : bound N ψ u E := (add_le_add le_rfl (div_le_div_of_nonneg_left
    (kinetic_nonneg _) (by positivity) (pow_le_pow_left₀ hh.le hu 2))).trans hn
  have hi := moves hw hs hp hD hψ hm hE hn₁ hu₁
    (hl.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))) ha ha' hat
  refine (he.gap (flip hi)).increase ?_
  have h₁ := gain_pos α
  have he' := mul_le_mul_of_nonneg_right (fare_bound hu₁ (ha.trans hat) hE)
    (show 0 ≤ gain α*D*√(volume L) by positivity)
  have ha₂ := mul_le_mul_of_nonneg_right (fare_bound ha₀ hat hE)
    (show 0 ≤ gain α*D*√(volume L) by positivity)
  unfold rate
  norm_num
  linarith only [he',ha₂,show 0 ≤ gain α*D*(a+E)*√(volume L)*t by positivity,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ gain α*D*√(volume L)*t by positivity)]

end Trellis
end Moat
