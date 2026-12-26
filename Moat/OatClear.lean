module

public import Moat.OatSupport

/-! # No low pair survives the four-leg correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Oat
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m P z l j K p q : Site L} {o : Bool}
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

open Moat.Fennel Moat.PairLog
variable {Q : Site L → Site L × Axial.Label L → E}
    {U : Site L → Site L → Site L → E} {p₀ : ℝ}
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝜶" => (1/(2*C))
local notation "𝑩" => (R*w)
local notation "𝑻" => (16*(R*w))
local notation "𝑷" => (Aster.window Z (R*w) θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

open Moat.Mirror
variable {I : Type} [Fintype I] {i : I}
    {P₀ : Site L → Site L → Site L → Wave (Space I (Site L))}

theorem exclude (hα : 0 < α) (ht : 0 ≤ t) (hh : θ ≤ α/4)
    (hr : Fringe.factor α*t ≤ α/4) (he : 0 ≤ e) (hd : d ≤ e^2)
    (hd' : d ≤ t) (hj : 10*e ≤ α/4)
    (hp : Place α t θ o k u (l+v)) :
    l ∉ 𝑺 ∨ v ∉ 𝑺 := by
  by_contra! h
  obtain ⟨i,hi⟩ := Dahlia.low_jac he hd h.1
  obtain ⟨j,hj'⟩ := Dahlia.low_jac he hd h.2
  have hl : height l ≤ d := mem_shell.mp (edges_subset _ _ _ h.1)
  have hv : height v ≤ d := mem_shell.mp (edges_subset _ _ _ h.2)
  have hu (i : Bool) : α ≤ jac i (-u) := by rw [Sill.jac_neg];exact hp.far.2 i
  let p := l+v+u
  have hg : gap (p+ -u) (l+v) ≤ 4*t := by
    rw [show p+ -u=l+v by unfold p;abel,gap_zero]
    positivity
  have hx := Fringe.match_pair hα ht (hp.joint.2.trans hh) (hu o) hp.joint.1
    ((Offset.height_neg u).trans_le hp.far.1) (hl.trans hd') (hv.trans hd') hg
  rcases hx with hx|hx
  · linarith only [hα,hr,hx,hj,hj',hu j,(perturb j v (-u)).1,gap_nonneg p l]
  linarith only [hα,hr,hx,hj,hi,hu i,(perturb i l (-u)).1,gap_nonneg p v]

omit [InnerProductSpace ℂ E] in
theorem clear (hα : 0 < α) (ht : 0 ≤ t) (hh : θ ≤ α/4)
    (hr : Fringe.factor α*t ≤ α/4) (he : 0 ≤ e) (hd : d ≤ e^2)
    (hd' : d ≤ t) (hj : 10*e ≤ α/4)
    (hp : ∀ k u P, U k u P ≠ 0 → Place α t θ o k u P ∧ d < height k ∧ d < height u) :
    Rowan.Clear 𝑺 U := by
  intro k u l v h
  obtain ⟨h₀,h₁,h₂⟩ := hp k u _ h
  exact ⟨fun hk => h₁.not_ge (mem_shell.mp (edges_subset _ _ _ hk)),
    fun hu => h₂.not_ge (mem_shell.mp (edges_subset _ _ _ hu)),
    exclude hα ht hh hr he hd hd' hj h₀⟩

theorem off (h : Rowan.Clear S P₀) (r : ℝ) (i : I) :
    Skein.Off S (Ginkgo.transport r i (Rowan.low S) P₀) := by
  intro k u v hp
  by_contra hn
  apply hp
  rw [Ginkgo.transport,sum_eq_zero,smul_zero]
  intro l _
  by_cases hl : l ∈ S
  · have hh : P₀ k u (l+v) = 0 := by
      by_contra he
      obtain ⟨hk,hu,hv⟩ := h _ _ _ _ he
      exact hn ⟨hk,hu,hv.resolve_left (not_not.mpr hl)⟩
    simp [hh]
  simp [Rowan.low,hl]

end Oat
end Moat
