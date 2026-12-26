module

public import Moat.FlaxAxis

/-! # Compare the maximizing arc with the axis selected by the total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => model p w n Y
local notation "𝑯" => (w/n*𝑉)

open Moat.Quill
variable {z : Size} {i : Bool} {α δ σ D : ℝ}
local notation "𝜂" => z.gapLimit
local notation "𝑱" => Compass.jacobian z.α 𝜂 z.σ
local notation "𝑻" => z.totalWidth

theorem match_arc (s : Mesh L z) (hα : 8*z.α ≤ p^6)
    (hv : Loam.cut p z.w v)
    (hp : Compass.Pair z.α 𝜂 𝑻 o P (P+v) (-v))
    (hk : Arc z.α 𝜂 z.σ i P k l) :
    i = o ∧ jac i l ≤ jac o v + 𝜂 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := limits s
  obtain ⟨hh,hl,_,ho,_,hb⟩ := hp
  obtain ⟨ha,hc,hg,hi,_,_⟩ := hk
  have hu := s.margin
  have ht := s.tip
  have h₀ := s.grid.angle
  have h₅ := mul_le_of_le_one_left s.narrow.le s.grid.unit
  have h₆ := (height_nonneg _).trans hh
  have hf := Fringe.match_pair (show 0 < 2*z.α by positivity)
    (show 0 ≤ 𝑻+z.σ by linarith only [h₆,s.narrow])
    (show jac o (P+v) ≤ 2*z.α/4 by linarith only [ho,h₂,h₀]) hb
    (hh.trans (le_add_of_nonneg_right s.narrow.le))
    (hl.trans (le_add_of_nonneg_right s.narrow.le))
    (ha.trans (h₅.trans (le_add_of_nonneg_left h₆)))
    (hc.trans (h₅.trans (le_add_of_nonneg_left h₆)))
    (by rw [add_neg_cancel_right];linarith only [hg,h₅,h₆,s.narrow])
  have hd : Fringe.factor (2*z.α)*(𝑻+z.σ) ≤ 𝜂 := by
    have hc := s.close
    norm_num at hc
    linarith only [hc,ht,hu,s.move]
  rcases hf with hf|hf
  · have he : i = o := by
      refine unique (k:=P+v) (by linarith only [hh,h₃,hu,h₁]) ?_
        (by linarith only [ho,h₁])
      linarith only [hi,(perturb i k (P+v)).1,hf,hd,h₁,gap_nonneg (-v) l]
    subst i
    rw [←Sill.jac_neg o v]
    have hg := (perturb o (-v) l).1
    rw [gap_comm l (-v)] at hg
    exact ⟨rfl,by linarith only [hg,hf,hd,gap_nonneg (P+v) k]⟩
  have hg := (perturb i k (-v)).1
  rw [Sill.jac_neg] at hg
  exfalso
  linarith only [hg,hf,hd,gap_nonneg (P+v) l,hi,h₂,hα,hv.1.1 i,h₀]

theorem jacobian (s : Mesh L z) (hB : z.B*z.w ≤ 𝑻) (hα : 8*z.α ≤ p^6)
    (hb : 1/p ≤ z.B) (hv : Loam.cut p z.w v)
    (hh : height (P+v) ≤ z.w) (ho : jac o (P+v) ≤ z.θ/64) :
    z.α ≤ 𝑱 P ∧ |𝑱 P-jac o v| ≤ 𝜂 := by
  have hp := pair s hB hα hb hv hh ho
  obtain ⟨h₁,h₂⟩ := hp.correct s.grid₀
  obtain ⟨i,k,l,hk,he⟩ := Compass.exists_arc (s.grid.angle.trans_le h₁)
  have h₃ := (match_arc s hα hv hp hk).2
  rw [Sill.jac_neg] at h₂
  rw [he] at h₃
  exact ⟨h₁,abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₃]⟩⟩

end Flax
end Moat
