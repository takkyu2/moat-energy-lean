module

public import Moat.BriarTips
public import Moat.BriarMatrix

/-! # Full and restricted costs for a contact on the physical mesh
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Briar
open Moat.Chords Moat.Skein Moat.Tray Moat.Atlas
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J] {n : ℕ}
    {σ t d w R e B C D α u θ : ℝ}
    {k p q : Site L} {x y : Index L}
    {S : Finset (Site L)}
local notation "𝑽" => volume L

variable {κ ν τ : Index L → Site L}
    {f h : Site L → ℝ} {A : Site L → J → ℝ} {m : Site L → Site L → ℝ}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))
local notation "𝛅" => (4*(n:ℝ)*step L)

open Moat.Quill Moat.Spectral Moat.Shear
variable {z : Size}
local notation "𝜎" => z.σ
local notation "𝜃" => z.θ
local notation "𝛏" => Vane.escape (Cloud.part L z.u) 8 𝜃 (2*𝜎)
local notation "𝖒" => (fun k p => 𝛏 k*𝛏 p)
local notation "𝖓" => (fun k p => 1-𝛏 k*𝛏 p)
local notation "𝓢" => (edges L (9*(4*𝜃)^2) (4*𝜎))
local notation "𝛥" => (4*((8:ℕ):ℝ)*step L)
local notation "𝕊" => (edges L (16*z.δ^2) z.h₀)


theorem smooth_pair (s : Mesh L z) :
    SoftPair z.d (4^8) 8 𝖒 ∧ SoftPair z.d (2+2*4^8) 8 𝖓 := by
  have hh := Vane.escape_soft s.move (by linarith only [s.top] : z.u ≤ 1) s.step s.smooth 𝜃 (2*𝜎) 8
  constructor
  · intro κ ν hk hp x
    simpa only [mul_one] using (hh _ hk x).times (hh _ hp x)
  intro κ ν hk hp x
  have ha : At z.d (Sq 1) 8 (fun _ : Index L => (1:ℝ)) x :=
    At.const (by norm_num [Sq]) (by norm_num [Sq]) _ _ _
  simpa only [mul_one,sub_eq_add_neg] using ha.plus (Tray.negative_pair hh κ ν hk hp x)

def full (z : Size) (C D R : ℝ) := 10*budget 8 (4^8) C D R 32 z.σ
def rest (z : Size) (C D R : ℝ) := 10*budget 8 (2+2*4^8) C D R (4608*z.θ) z.σ

theorem result (s : Mesh L z) (hθ : 𝜃 ≤ 1/16) (hσ : 𝜎 ≤ 𝜃^2)
    (hf : Soft z.d C 8 f) (hh : Soft z.d 1 8 h) (hA : Coeff z.d D 8 A)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf' : ∀ P, f P ≠ 0 → gap P 0+𝛥 ≤ R)
    (hh' : ∀ q, h q ≠ 0 → 𝜎^2 ≤ height q^2)
    (hR : 0 < R) (hu : R ≤ 1/2) (hl : 1 ≤ R*L) :
    Regular z.d (full z C D R) 8 (Flux.matrix 𝜎 𝖒 (row f h A)) ∧
    Regular z.d (rest z C D R) 8 (Flux.matrix 𝜎 𝖓 (row f h A)) := by
  obtain ⟨h₁,h₂⟩ := smooth_pair s
  refine ⟨Briar.matrix s.step s.wave s.short s.path h₁ hf hh hA (by positivity) hC hD
    (S:=univ) (by intro k p i j _ _ _; exact Or.inl (mem_univ i)) hf' hh' hR hu hl
    (Briar.total s.narrow s.large),
    Briar.matrix s.step s.wave s.short s.path h₂ hf hh hA (by positivity) hC hD
    (restrict s hθ hσ) hf' hh' hR hu hl (count s hθ hσ)⟩

end Briar
end Moat
