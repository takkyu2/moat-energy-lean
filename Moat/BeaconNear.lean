module

public import Moat.BeaconRead

/-! # A volume-uniform error estimate for the filtered low term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
variable {T U : Bool → Mirror.Test I L} {f σ h : Site L → ℝ}
    {Y W : Finset (Site L)} {S : Bool → Site L → ℝ} {ε : ℝ}
theorem rough (hd : 1 < d) (hu : ‖ψ‖ = 1) (hb : ∀ o y v, ‖T o y v‖ ≤ a*‖v‖)
    (hs : ∀ o, area (S o) ≤ b) :
    Ray.loadSq d S T ψ ≤ (4*a^2*b)*volume L := by
  have he (k y : Site L) :
      ‖Ray.blend d S T ψ k y‖^2 ≤ (2*a^2)*(S true k ^ 2+S false k ^ 2) := by
    have hh (o : Bool) : ‖(S o k:ℂ) • T o y (record I d ψ)‖ ≤ |S o k| *a := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [preserve I hd,hu,mul_one] using hb o y (record I d ψ)
    rw [Ray.blend,Fintype.sum_bool]
    refine (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le ..).trans (add_le_add (hh true) (hh false))) 2).trans ?_
    have hv := sq_nonneg (|S true k| *a - |S false k| *a)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hv
    rw [add_sq,mul_pow,mul_pow,sq_abs,sq_abs]
    linarith only [hv]
  rw [Ray.loadSq,sum_comm]
  have h (y : Site L) : ∑ k, ‖Ray.blend d S T ψ k y‖^2 ≤ 4*a^2*b := by
    refine (sum_le_sum (fun k _ => he k y)).trans ?_
    rw [←mul_sum,sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hs true) (hs false))
      (show 0 ≤ 2*a^2 by positivity)).trans_eq (by ring)
  refine (sum_le_sum (fun y _ => h y)).trans_eq ?_
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,volume,mul_comm]

theorem cost (p : Zone x z) (hd : 1 < d) (hz : Sieve.Bounded σ)
    (ht : ∀ o y, idle d (T o y)) (hb : ∀ o y v, ‖T o y v‖ ≤ a*‖v‖)
    (hδ : 0 < δ) (hδ' : δ * Ascent.width x z ≤ 1/20)
    (hc : 0 < C) (hc' : b ≤ C^2)
    (hh : ∀ o k, |S o k| ≤ C/Ascent.width x z)
    (hw : ∀ o, area (S o) ≤ b*volume L/Ascent.width x z)
    (hf : Across.UnitMask f) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (he : Ray.factor Bool (4000000*a) C δ*x*z^3 ≤ ε)
    (g : Site L → ℝ) :
    Ascent.width x z*(Sieve.near σ d (Ray.offset L δ x z) g f S T ψ)^2 ≤
      (4*d*a^2*b+ε)*volume L*Spectral.mass ψ g := by
  have hl := rough hd hψ.unit hb hw
  have hm : Ray.loadSq d S T ψ ≤ (4*a^2*b*volume L)*volume L/Ascent.width x z :=
    hl.trans_eq (by ring)
  have h₁ (k : Site L) : |f k| ≤ 1 := by rw [abs_of_nonneg (hf k).1]; exact (hf k).2
  exact (Sieve.first_channel hz hd h₁ ht hb p hδ hδ' hc hh
    (fun o => Receiver.size p hc hc' (hw o)) ((hf.mass_le hψ).trans hn)
    he hm g).trans_eq (by ring)

theorem near_le (p : Zone x z) (hd : 1 < d) (hz : Sieve.Bounded σ)
    (ht : ∀ o y, idle d (T o y)) (hb : ∀ o y v, ‖T o y v‖ ≤ a*‖v‖)
    (hδ : 0 < δ) (hδ' : δ * Ascent.width x z ≤ 1/20)
    (hc : 0 < C) (hc' : b ≤ C^2) (hb₀ : 0 ≤ b) (ha : 0 < a) (hH : 0 < H)
    (hh : ∀ o k, |S o k| ≤ C/Ascent.width x z)
    (hw : ∀ o, area (S o) ≤ b*volume L/Ascent.width x z)
    (hf : Across.UnitMask f) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (hk : kinetic ψ ≤ H^2*(x^10/z^2)*volume L)
    (he : Ray.factor Bool (4000000*a) C δ*x*z^3 ≤ a^2)
    (hg : ∀ k, |g k| ≤ height k) :
    |Sieve.near σ d (Ray.offset L δ x z) g f S T ψ| ≤
      (4*d*b+1)*H*a*x^4*volume L := by
  have hx := p.pos
  have hZ := p.zpos
  have hv := volume_pos L
  have hd' := zero_lt_one.trans hd
  have hb' : 1 ≤ 4*d*b+1 := le_add_of_nonneg_left (by positivity)
  have hm : Spectral.mass ψ g ≤ kinetic ψ := by
    rw [kinetic_eq]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [height,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg k) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ p.width_pos
  refine (cost p hd hz ht hb hδ hδ' hc hc' hh hw hf hψ hn he g).trans ?_
  refine (mul_le_mul_of_nonneg_left (hm.trans hk) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_right (le_self_pow₀ hb' (by decide : 2 ≠ 0))
    (by positivity : 0 ≤ H^2*a^2*(x^10/z^2)*volume L^2) using 1 <;>
    first | ring1 | (unfold Ascent.width; ring)

end Beacon
end Moat
