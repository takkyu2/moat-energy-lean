module

public import Moat.AegisRearShift
public import Moat.EscortList

/-! # Lifting a weighted column bound through the exchanged filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Alder
open Moat.Chords Moat.Spectral Moat.Pane Moat.Cloud Moat.Receiver Moat.Mirror
open Moat.LocalTest Moat.Aperture Moat.Across Moat.Guard Moat.Escort
variable {L : ℕ} [NeZero L] {Z W S : Finset (Site L)}
    {I J K E H : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K] [Fintype E] [Fintype H]
    {V : Site L → Bool × K → Op I (Site L)}
    {f g : Site L → ℝ} {U : J → Site L → ℝ} {i j l n : I}
    {a b d β t r B : ℝ} {ha : 0 < a}
local notation "𝔸" => send d β b i j l W f g U ha i f
local notation "𝔹" => send d β b i j l W f g U ha j g
local notation "𝛘" => Roving.pad Z W r
local notation "𝑮" => Escort.price I d r t a β

theorem local_bound (hd : 1 < d) (hw : Admissible (8*r) W)
    (ht : 0 < t) (htr : t ≤ 8*r) (ht' : t ≤ 1/100) (hL : 1 ≤ t*L)
    (hg : ∀ k, |g k| ≤ 1) (he : ∀ k, g k ≠ 0 → k ∈ shell L t)
    (hβ : 0 < β) (hp : 𝑮 ≤ 1)
    (hi : i ≠ j) (hl : i ≠ l)
    (hz : Frame r Z) (A : E → Op I (Site L))
    (hc : ∀ e T, idle d T → ∀ w, A e (T w) = T (A e w))
    (x : Site L) (c : K → Site L) (v : Wave (Space I (Site L)))
    (hV : ∀ y, (‖brick Z x y‖^4)^2*(∑ k, ∑ e, ‖A e (V y k v)‖^2) ≤ B) :
    ∑ k, ∑ e, ‖A e (combine 𝔸 𝔹 𝛘 c V x k v)‖^2 ≤ 4*B := by
  have h₀ := hV x
  rw [Valve.brick_self hz.pos,norm_one,one_pow,one_pow,one_mul] at h₀
  have hb : 0 ≤ B := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans h₀
  have h₁ : ∑ k, ∑ e, ‖A e (carry 𝔸 V x k v)‖^2 ≤ B := by
    refine le_trans (sum_le_sum fun k _ => sum_le_sum fun e _ => ?_) h₀
    rw [carry,LinearMap.comp_apply,hc _ _ (send_idle d β b i j l W f g U ha i f x)]
    exact pow_le_pow_left₀ (norm_nonneg _) (send_bound hi hl ..) _
  have h₂ : ∑ k, ∑ e, ‖A e (Conduit.modulate 𝛘 c (carry 𝔹 V) x k v)‖^2 ≤ B := by
    have ht₀ := Escort.filtered (Z:=Z) (σ:=fun k : (Bool × K) × E => fun p => 𝛘 (p-c k.1.2))
      (A₀:=fun k => A k.2) (V₁:=fun y k => V y k.1)
      (μ:=fun k y => Roving.multiplier Z (c k.1.2) x y)
      hd hw ht htr ht' hL hg he hβ ha hb b i j l f U v x
      (fun k y => Roving.kernel_eq hw Z (c k.1.2) x y)
      (fun k y => Roving.modulus Z (c k.1.2) x y)
      (fun _ _ => hc _ _ (send_idle d β b i j l W f g U ha j g _)) (fun y => by rw [Fintype.sum_prod_type]; exact hV y)
    rw [Fintype.sum_prod_type] at ht₀
    exact ht₀.trans (mul_le_of_le_one_left hb hp)
  simp only [combine,Pi.add_apply,LinearMap.add_apply,map_add]
  simpa only [Fintype.sum_prod_type] using double
    (v:=fun p : (Bool × K) × E => A p.2 (carry 𝔸 V x p.1 v))
    (w:=fun p : (Bool × K) × E => A p.2 (Conduit.modulate 𝛘 c (carry 𝔹 V) x p.1 v))
    (B:=B) (by rw [Fintype.sum_prod_type]; exact h₁) (by rw [Fintype.sum_prod_type]; exact h₂)

end Alder
end Moat
