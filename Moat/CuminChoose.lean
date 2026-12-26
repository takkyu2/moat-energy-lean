module

public import Moat.CuminResult

/-! # Choice of the measurement width and accuracy for a fixed four-leg profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cumin
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o i : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

local notation "𝒦" => (k+u+v)
local notation "𝓕" => (Dahlia.model b h o W Y)

local notation "𝓜" => (Fennel.prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.Fennel Moat.PairLog
variable {s : ℝ} {U V : Site L → Site L → Site L → E}
local notation "𝑱₀" => (24*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))
local notation "𝑽₀" => (2*C*w)

theorem choose (hC : 0 < C) (R : ℝ) (he : 0 < e) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ τ in 𝓝[>] (0:ℝ), 37*τ+14*δ ≤ 1/(16*C) ∧ loss C R δ τ ≤ e := by
  have h₁ : Continuous (fun δ : ℝ => 2*rate C δ) := by unfold rate;fun_prop
  have h₂ : 2*rate C 0 < e := by simpa [rate] using he
  have h₃ : Continuous (fun δ : ℝ => 14*δ) := by fun_prop
  have h₄ : 14*(0:ℝ) < 1/(16*C) := by rw [mul_zero];positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    (h₁.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).eventually (gt_mem_nhds h₂),
    (h₃.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).eventually (gt_mem_nhds h₄)]
    with δ hδ hδ' hε hr
  refine ⟨hδ,le_of_lt hδ',?_⟩
  have ht : Continuous (fun τ => loss C R δ τ) := by unfold loss cost;fun_prop
  have hh : loss C R δ 0 < e := by simpa [loss,cost] using hε
  have ht' : Continuous (fun τ : ℝ => 37*τ+14*δ) := by fun_prop
  have hh' : 37*0+14*δ < 1/(16*C) := by simpa using hr
  filter_upwards [(ht'.continuousWithinAt (x:=0)).eventually (gt_mem_nhds hh'),
    (ht.continuousWithinAt (x:=0)).eventually (gt_mem_nhds hh)]
    with τ h h' using ⟨le_of_lt h,le_of_lt h'⟩

end Cumin
end Moat
