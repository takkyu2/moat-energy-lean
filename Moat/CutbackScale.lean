module

public import Moat.CutbackChoice

/-! # The physical signal after restricting the tip and far legs to unequal annuli
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {a b R₁ R₂ : ℝ} {M : Family L I J}
open Moat.Mirror Moat.Receiver
variable {U : Type} [Fintype U] [Nonempty U] {G : ℝ}
    {V : Site L → Bool × I → Op U (Site L)} {F : Bool → J → Site L → ℝ}
    {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
open Moat.Ascent
variable {x z₀ Λ H B₀ c : ℝ}

omit [NeZero L] in
theorem wider (hf : Packet d R₁ X P A f) (h : R₁ ≤ R₂) : Packet d R₂ X P A f where
  scale := hf.scale
  amplitude := hf.amplitude
  count := hf.count
  cost := hf.cost
  pos := hf.pos
  thin := hf.thin
  regular := hf.regular
  localize i := by
    obtain ⟨z,hz⟩ := hf.localize i
    exact ⟨z,fun k hk => (hz k hk).trans h⟩

theorem reduce (s : Zone x z₀) (hr : 1 < r) (hH : 0 < H) (j : U)
    (hV : ∀ y u, idle r (flat (Relay.privateList r j (byAxis I F) V) y u))
    (hT : ∀ y v, ∑ k, ‖flat (Relay.privateList r j (byAxis I F) V) y k v‖^2 ≤
      H/(x^2*z₀^2)*‖v‖^2)
    (hψ : State σ N ψ) (hC : 0 < C) (hn : (N:ℝ) ≤ C*x^4*volume L)
    (hk : kinetic ψ ≤ C*x^10/z₀^2*volume L)
    (hu : ∀ o, Packet (d*x^2*z₀^2) (R₁*x^2*z₀^2) X P A (u o))
    (hw : ∀ o, Packet (d*x^2*z₀^2) (R₂*x^2*z₀^2) Y Q A (w o))
    (hu' : ∀ o, Receiver.inside (d*x^2*z₀^2) (u o))
    (hw' : ∀ o, Receiver.inside (d*x^2*z₀^2) (w o))
    (hb : 1 ≤ B₀) (hab : B₀ ≤ Λ) (had : Λ ≤ d*z₀) (hd : d*x^2*z₀^2 ≤ 1/100)
    (hL : 1 ≤ x^3/z₀*L) (h₀ : 0 < d) (hrd : d ≤ R₁) (hrr : R₁ ≤ R₂) :
    |Receiver.line r F V u w ψ - Receiver.line r F V
      (restrict (Λ*Ascent.width x z₀) u) (restrict (B₀*Ascent.width x z₀) w) ψ| ≤
        price H (1+C) A R₁ R₂ Λ B₀*x^4*volume L := by
  have hx := s.pos
  have hz := s.zpos
  have hb₀ := zero_lt_one.trans_le hb
  have h₁ := h₀.trans_le hrd
  have h₂ := h₁.trans_le hrr
  have ha := hb₀.trans_le hab
  have hw₀ := s.width_pos
  have h₃ : Λ*Ascent.width x z₀ ≤ d*x^2*z₀^2 := by
    have hi := had.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ s.one (by decide : 4 ≠ 0)) h₀.le)
    rw [Ascent.width,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg x)]
  have h₄ : x^3/z₀ ≤ Λ*Ascent.width x z₀ := by
    have hi := (s.use (by decide : 1 ≤ 100)).trans (hb.trans hab)
    rw [pow_one] at hi
    rw [Ascent.width]
    field_simp
    exact hi
  refine le_trans ?_ (scaled_cost s hH.le hC (hu false).nonneg h₁.le h₂.le ha hb₀ hn hk)
  exact shift hr (by positivity : 0 < H/(x^2*z₀^2)) j hV hT hψ hu hw hu' hw'
    (mul_pos hb₀ hw₀) (mul_le_mul_of_nonneg_right hab hw₀.le) h₃ hd
    (hL.trans (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _))) (by gcongr) (by gcongr)

end Cutback
end Moat
