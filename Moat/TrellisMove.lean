module

public import Moat.TrellisBlur

/-! # Charge for varying the averaging radius under repeated smoothing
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

theorem flip {S : Finset (Site L)} (h : Side.Charged (bundle ψ M (X-Y')) ψ S G) :
    Side.Charged (bundle ψ M (Y'-X)) ψ S G := by
  intro T R ht hr
  have he := h T R ht hr
  rw [rect_bundle_sub] at he
  rwa [rect_bundle_sub,abs_sub_comm]

def rate (L : ℕ) (α D E a : ℝ) := 64*(gain α*D)*(a+E)*√(volume L)

theorem rate_pos (L : ℕ) (α : ℝ) (hp : 0 ≤ D) (hE : 0 ≤ E) (ha : 0 ≤ a) :
    0 ≤ rate L α D E a := by
  have := gain_pos α
  unfold rate
  positivity

theorem fare_bound (hu : 0 < u) (ht : u ≤ t) (hE : 0 ≤ E) :
    u*fare t u E ≤ (u+E)*t := by
  have h₁ : 1 ≤ t/u := (one_le_div hu).mpr ht
  have h₂ : √(t/u) ≤ t/u := by
    apply le_of_sq_le_sq _ (zero_le_one.trans h₁)
    rw [sq_sqrt (zero_le_one.trans h₁),sq]
    exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₁
  have h₃ := (le_div_iff₀ hu).mp h₂
  unfold fare
  linarith only [mul_le_mul_of_nonneg_right h₃ hE]

include hw hs hp hD hψ hm hE hn hh hl

theorem shifted (hu : h ≤ u) (hu' : u ≤ 1/20) (ht : u ≤ t) (hu₀ : 14*u ≤ t) :
    Side.Charged (bundle ψ M (placed α C u F 8 - target α C u F))
      ψ (shell L t) (gain α * (D*(4*(7:ℕ)*u)) * fare t u E * √(volume L)) := by
  rw [show (8:ℕ) = 7+1 from rfl,one_step]
  have hv := hh.trans_le hu
  have haL := hl.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  intro S R hS hR
  refine cost_le (W:=fun p _ => (Tray.run (part L u) (lift α C F) 7 - lift α C F) p)
    hw.transverse hv hu' ht haL hE (hn.mono hh hu) hψ hm hS hR
    (fun _ _ _ hr => visible hw (support_bound hv hu') (hv.le.trans ht)
      (by norm_num; linarith only [hu₀]) hr) (by positivity) ?_
  intro H hg p q hr c hc
  exact Track.fixed _ _ _ _ (sq_nonneg _) (square hw hs hD
    (Patchwork.part_pos L hv hu') (support_bound hv hu') 7 p)

theorem local_change (hu : h ≤ u) (hu' : u ≤ 1/20) (ht : u ≤ t) (hu₀ : 14*u ≤ t) :
    Side.Charged (bundle ψ M (placed α C u F 8 - target α C h F))
      ψ (shell L t) (rate L α D E u*t) := by
  have he := shifted hw hs hp hD hψ hm hE hn hh hl hu hu' ht hu₀
  have hi := moves hw hs hp hD hψ hm hE hn hh hl hu hu' ht
  refine (he.gap hi).increase ?_
  have hv := hh.trans_le hu
  have ht₁ := hv.trans_le ht
  have h₁ := gain_pos α
  have he' := mul_le_mul_of_nonneg_right (fare_bound hv ht hE)
    (show 0 ≤ gain α*D*√(volume L) by positivity)
  unfold rate
  norm_num
  linarith only [he',show 0 ≤ gain α*D*(u+E)*√(volume L)*t by positivity]

end Trellis
end Moat
