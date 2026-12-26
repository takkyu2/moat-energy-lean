module

public import Moat.ReceiverBudget
public import Moat.SieveFirst

/-! # The low radial estimate for the same seeded record
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}
variable {p₀ : Bool × K → Site L → ℝ} {g D₁ D₂ : ℝ}
open Moat.Valve
variable {f₁ : K → Site L → ℝ} {f₂ : H → Site L → ℝ}
variable {W₀ : Mirror.Test I L}
variable {hx : 0 < x^4} {hg : 0 < g}
open Moat.Cloud
variable {Z : Finset (Site L)} {m v : Site L → ℝ} {U₀ : Bool → Site L → ℝ}

theorem size (s₀ : Zone x z) (hC : 0 < C) (hb : b ≤ C^2)
    (ha : area f ≤ b*volume L/Ascent.width x z) :
    √(area f) ≤ C*L*z/x := by
  have hx := s₀.pos
  have hz := s₀.zpos
  have hv := volume_pos L
  refine sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hv.le)
    s₀.width_pos.le) ?_
  rw [volume,Ascent.width]
  exact le_of_eq (by field_simp)

theorem first_sieve {σ : Site L → ℝ} (s₀ : Zone x z) (hr : 1 < r) (h : Palette i o j l)
    (hC : 0 < C) (hb : b ≤ C^2)
    (hp : disjoint p₀) (ht : fee I r * (area f/volume L) ≤ g)
    (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (hx : 0 < x^4) (hg : 0 < g)
    (hz : Sieve.Bounded σ) (hd : 0 < δ) (hδ : δ * Ascent.width x z ≤ 1/20)
    (hε : Ray.factor Bool (4000000*1) C δ * x*z^3 ≤ t)
    (hh : ∀ i k, |U₀ i k| ≤ C/Ascent.width x z)
    (ha : ∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z)
    (hm : ∀ q, |m q| ≤ 1) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (v : Site L → ℝ) :
    let A₀ := prime r x z i o j l p₀ e F f hx hg
    Ascent.width x z *
      (Sieve.near σ r (Ray.offset L δ x z) v m U₀ A₀ ψ)^2 ≤
        (r*(b*Ray.quota r A₀ ψ) + t*volume L) * Spectral.mass ψ v := by
  let A₀ := prime r x z i o j l p₀ e F f hx hg
  have hm' : Spectral.mass ψ m ≤ 2*x^4*volume L := by
    refine le_trans ?_ hn
    rw [←mode_mass hψ]
    refine sum_le_sum fun k _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hm k) 2
  have hload : Ray.loadSq r U₀ A₀ ψ ≤ b*Ray.quota r A₀ ψ * volume L / Ascent.width x z := by
    refine (Ray.split_load (A:=A₀) (ψ:=ψ) (r:=r)
      (fun y => aligned hr hp i _ y (record I r ψ)) ha).trans_eq ?_
    ring
  exact Sieve.first_channel hz hr hm (prime_idle _ _ _ _ _ _ _ _ _ _ _ _ _)
    (prime_bound hr h hp ht e F hx hg z) s₀ hd hδ hC hh (fun i => size s₀ hC hb (ha i))
    hm' hε hload v

theorem first (s₀ : Zone x z) (hr : 1 < r) (h : Palette i o j l)
    (hC : 0 < C) (hb : b ≤ C^2)
    (hp : disjoint p₀) (ht : fee I r * (area f/volume L) ≤ g)
    (e : E → Site L → ℝ) (F : Bool → H → Site L → ℝ)
    (hx : 0 < x^4) (hg : 0 < g)
    (hz : Admissible d Z) (hd : 0 < δ) (hδ : δ * Ascent.width x z ≤ 1/20)
    (hε : Ray.factor Bool (4000000*1) C δ * x*z^3 ≤ t)
    (hh : ∀ i k, |U₀ i k| ≤ C/Ascent.width x z)
    (ha : ∀ i, area (U₀ i) ≤ b*volume L/Ascent.width x z)
    (hm : ∀ q, |m q| ≤ 1) (hψ : State .hard N ψ) (hn : (N:ℝ) ≤ 2*x^4*volume L)
    (v : Site L → ℝ) :
    let A₀ := prime r x z i o j l p₀ e F f hx hg
    Ascent.width x z *
      (Ray.near Z d r (Ray.offset L δ x z) v m U₀ A₀ ψ)^2 ≤
        (r*(b*Ray.quota r A₀ ψ) + t*volume L) * Spectral.mass ψ v :=
  first_sieve s₀ hr h hC hb hp ht e F hx hg (Sieve.screen hz) hd hδ hε hh ha hm hψ hn v

end Receiver
end Moat
