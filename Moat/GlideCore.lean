module

public import Moat.GlidePrice

/-! # Central rectangle of the transverse difference, after averaging on the shell scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Glide
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}


def core (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ : ℝ) :=
  Pane.error Z f g (liftAt Z f g r τ)

theorem core_visible (p : Sector r τ Z f g) (h : Blur τ a Y) (hat : a ≤ t)
    (ht : 10^4*t ≤ τ^2) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t)
    (he : Visible Y S R (core Z f g r τ) P q) :
    (Anchor τ t P ∧ Nearby τ t P q) ∧ radius (P-q) q ≤ 10^16*t := by
  obtain ⟨hq,k,hk,z,hz,rfl,i,hi⟩ := he
  have h₁ : Thin t q := mem_shell.mp (hr hq)
  have h₂ : Thin t k := mem_shell.mp (hs hk)
  have h₃ : SpanPair.dist τ (k+q+z-q) k ≤ t := by
    rw [add_right_comm,add_sub_cancel_right]
    exact (h.shift _ hz _).trans hat
  have ha := p.error_anchor (h.size.trans_le hat) ht h₂ h₁ h₃ ((h.shift _ hz _).trans hat) hi
  exact ⟨⟨ha.1,h.near hz hat (by linarith only [ht,hat,h.size]) h₂ h₁⟩,ha.2⟩

theorem core_control (p : Sector r τ Z f g) (h : Blur τ a Y) (hat : a ≤ t)
    (ht : 10^4*t ≤ τ^2) (ht' : t ≤ r*τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t)
    (hh : Track.Grid L H (t/τ)) (he : Visible Y S R (core Z f g r τ) P q)
    (hc : Offset H k q) :
    Control H (core Z f g r τ) P k ((10^52*(t/(r*τ)))^2) := by
  have hτ := h.theta
  have h₀ := p.window.1
  have hn := h.size.trans_le hat
  have hx := core_visible p h hat ht hs hr he
  have hu := controlled p.window p.inner p.outer hh (by positivity) ((div_le_iff₀ hτ).mpr ht')
    (p.error P q) hc
  intro x y
  refine (hu x y).trans ?_
  have hy := pow_le_pow_left₀ (div_nonneg (radius_nonneg ..) (by positivity))
    (div_le_div_of_nonneg_right hx.2 (by positivity : 0 ≤ r*τ)) 2
  rw [mul_div_assoc,mul_pow] at hy
  rw [show t/τ/r = t/(r*τ) by ring,mul_pow (10^52:ℝ)]
  linarith only [hy,sq_nonneg (t/(r*τ))]

theorem central (p : Sector r τ Z f g) (h : Blur τ a Y) (hat : a ≤ t)
    (ht : 10^4*t ≤ τ^2) (ht' : t ≤ r*τ) (hl : 1 ≤ t*L)
    (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1) :
    |rect (bundle ψ M (smear Y (Track.mask (core Z f g r τ)))) S R| ≤
      10^70*(10^52*(t/(r*τ)))*fare ψ S R τ t a := by
  have := h.theta
  have := p.window.1
  have := h.size.trans_le hat
  exact estimate h hat hl hr hm hu (fun _ _ he => (core_visible p h hat ht hs hr he).1)
    (by positivity) (fun hh _ _ he _ hc => core_control p h hat ht ht' hs hr hh he hc)

end Glide
end Moat
