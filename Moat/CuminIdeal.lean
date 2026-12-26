module

public import Moat.CuminRegion

/-! # Pointwise comparison with the unaveraged profile and its support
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

local notation "𝛥" => (2*(n:ℝ)*r)
local notation "𝜀" => (C*(12*(4*𝛥+28*(δ*w))/w))
local notation "𝖒" => (Fennel.model W 𝓓 Y)

def ideal (w : ℝ) (β : Transfer.Point → ℝ) (o : Bool) (Y : 𝑲 → E)
    (k u v : 𝑲) :=
  (Dill.sample w β o (Hyssop.sign o (k+u+v)) (k-(k+u+v)) u : ℂ) • fourier Y (k+u+v)

theorem point (hL : 4 ∣ L) (hs : Ribbon.Scale x L α B w) (h : Dill.Tame C β)
    (hx : 4*x^350 ≤ 1/8) (hw : C*w ≤ 1/16) (hθ : θ ≤ x^360)
    (hz : ∀ K, fourier Y K ≠ 0 → height K ≤ τ*w ∧ jac o K ≤ θ/2)
    (hδ : 14*(δ*w) ≤ θ/2) (ht : τ*w+14*(δ*w) ≤ w/(16*C))
    (hW : Frame (δ*w) W) (hX : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (he : 4*𝛥 + 28*(δ*w) ≤ 1/16) (k u v : 𝑲) :
    ‖(𝖒 - ideal w β o Y) k u v‖ ≤ 𝜀*‖fourier Y (k+u+v)‖ := by
  simp only [Pi.sub_apply,Fennel.model,ideal,←sub_smul,←Complex.ofReal_sub,norm_smul,
    Complex.norm_real,Real.norm_eq_abs]
  by_cases hh : fourier Y (k+u+v) = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_right (Dill.average hL hs h hx hw hθ (hz _ hh).1 (hz _ hh).2
    hδ ht hW hX hr he k u) (norm_nonneg _)

theorem support (h : Dill.Tame C β) (hw : 0 < w)
    (hW : Frame (δ*w) W) (hd : δ ≤ 1)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hp : (Fennel.model W F Y - ideal w β o Y) k u v ≠ 0) :
    Near C w 𝒦 k u := by
  by_cases hh : Fennel.mean W F 𝒦 k u = 0
  · apply of_sample (i:=Hyssop.sign o 𝒦) (o:=o) h hw
    intro h₁
    exact hp (by simp [Fennel.model,ideal,hh,h₁])
  exact of_mean h.one hw hd hW (fun m => hf m k u) hh

end Cumin
end Moat
