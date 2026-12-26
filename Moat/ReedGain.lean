module

public import Moat.ReedFree

/-! # The outgoing cost of one recorded arc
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
def gain (I : Type) [Fintype I] (d a b A : ℝ) := 2*√(1/b^2+Mirror.fee I d*A/a)

theorem gain_pos (hd : 1 < d) (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (I : Type) [Fintype I] [Nonempty I] : 0 < gain I d a b A := by
  have := Mirror.fee_pos I hd
  unfold gain
  positivity

theorem outgoing (hd : 1 < d) (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (hQ : contains Q U) (he : ∑ k, area (Q k) ≤ A*volume L)
    (ht : ∀ y v, ‖T y v‖ ≤ 2*‖v‖)
    (β : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖put d l (Q k) (arm d β b i j l W f g U ha T) y v‖^2 ≤
      gain I d a b A ^ 2 * ‖v‖^2 := by
  have h₀ := Mirror.fee_pos I hd
  have h₁ : 0 ≤ 1/b^2+Mirror.fee I d*A/a := by positivity
  have hr : Guard.Included (scaled b (port d l U y)) (Escort.reserve d β b j l W g U y) :=
    Guard.right _ _
  have hh := Receiver.created ha hb (mul_nonneg h₀.le hA) hr
    (R:=fun _ : Unit => port d l Q y)
    (fun _ => included hQ d l y) (fun _ => Receiver.trace hd l he y)
    (Escort.singleton (Axial.field d i f y)) (T y v)
  rw [Fintype.sum_unique] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (ht y v) 2) h₁).trans_eq ?_)
  rw [gain,mul_pow,mul_pow,sq_sqrt h₁]
  ring

theorem arc (hd : 1 < d) (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (hQ : contains Q U) (he : ∑ k, area (Q k) ≤ A*volume L)
    (hi : ∀ y, idle d (T y)) (ht : ∀ y v, ‖T y v‖ ≤ 2*‖v‖)
    (β : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ) :
    Free (family d l (gain I d a b A) Q (arm d β b i j l W f g U ha T)) :=
  free hd (gain_pos hd ha hb hA I) l (arm_idle d β b i j l W f g U ha hi)
    (outgoing hd ha hb hA hQ he ht β i j l W f g)

theorem result (hd : 1 < d) (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A)
    (hQ : contains (back Z Y W p₀) U) (he : ∑ k, area (back Z Y W p₀ k) ≤ A*volume L)
    (hi : ∀ y, idle d (T y)) (ht : ∀ y v, ‖T y v‖ ≤ 2*‖v‖)
    (β : ℝ) (i j l : I) (W₀ : Finset (Site L)) (f g m : Site L → ℝ)
    (ψ : Wave (Site L)) :
    let H := Escort.send d β b i j l W₀ f g U ha i f
    let H' := Escort.send d β b i j l W₀ f g U ha j g
    ∃ M : Family L Unit (Site L), Free M ∧
      P ψ (Sieve.mask (Plateau.gate Z Y W) (tag d (fun y => (H y+H' y) ∘ₗ T y))) m p₀ =
        gain I d a b A * Localized.line M ψ (f+g) (Screen.front Z m) := by
  intro H H'
  refine ⟨_,arc hd ha hb hA hQ he hi ht β i j l W₀ f g,?_⟩
  have hh : (fun y => (H y+H' y) ∘ₗ T y) = put d i f (arm d β b i j l W₀ f g U ha T) +
      put d j g (arm d β b i j l W₀ f g U ha T) := by
    funext y
    apply LinearMap.ext
    intro v
    simp only [H,H',Escort.send,put,arm,LinearMap.comp_apply,
      LinearMap.add_apply,Pi.add_apply]
  rw [hh]
  exact into hd (gain_pos hd ha hb hA I) i j l ψ _ Z Y W f g m p₀

end Reed
end Moat
