module

public import Moat.BriarRail
public import Moat.QuillSupport
public import Moat.CoralTilt
public import Moat.AxialArea

/-! # Small angular measure in the complementary leg multiplier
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


theorem tip (s : Mesh L z) (hθ : 𝜃 ≤ 1/16) (hσ : 𝜎 ≤ 𝜃^2)
    (hk : 𝛏 k ≠ 1) (hi : gap p k ≤ 𝛥) : p ∈ 𝓢 := by
  have hh : Vane.sleeve (Cloud.part L z.u) 8 𝜃 (2*𝜎) k ≠ 0 :=
    fun h => hk (by rw [Vane.escape,h,sub_zero])
  obtain ⟨hr,o,ho⟩ := Vane.tip_live s.small s.tip hh
  have hj := (abs_le.mp (Coral.slide o p k)).2
  have h₁ : 4*𝜎 ≤ (4*𝜃)^2 := by nlinarith only [hσ,sq_nonneg 𝜃]
  have h₂ : 4*𝜎 ≤ 1/4 := by nlinarith only [s.tip,hθ,hσ]
  have hd := s.shift
  have he := s.path
  have hx := step_pos L
  norm_num at he hd hi hr ho
  have ht : 0 < 4*𝜃 := mul_pos (by norm_num) s.tip
  have hm : height p ≤ 4*𝜎 := by linarith only [hr,change_g p k,hi,hd,he,hx]
  have hv : jac o p ≤ 4*𝜃 := by
    have hw : 𝜎 ≤ 𝜃 := by nlinarith only [s.tip,hθ,hσ]
    linarith only [ho,hj,hi,hd,he,hx,hw]
  refine Axial.edge_mem (o:=o) ht h₂ h₁ ?_
  rw [Axial.cap,Spectral.cut,ite_eq_left (mem_shell.mpr hm),EdgeMask.tip_core ht hv]
  exact one_ne_zero

theorem restrict (s : Mesh L z) (hθ : 𝜃 ≤ 1/16) (hσ : 𝜎 ≤ 𝜃^2) :
    Briar.hit 8 𝓢 𝖓 := by
  intro k p i j h hi hj
  by_cases hk : 𝛏 k = 1
  · exact Or.inr (tip s hθ hσ (fun hp => h (by simp [hk,hp])) hj)
  exact Or.inl (tip s hθ hσ hk hi)

theorem count (s : Mesh L z) (hθ : 𝜃 ≤ 1/16) (hσ : 𝜎 ≤ 𝜃^2) :
    (∑ k ∈ 𝓢, radial 𝜎 k) ≤ (4608*𝜃)*𝑽/𝜎 := by
  have hp := s.narrow
  have ht := s.tip
  have hc : 9*(4*𝜃)^2 ≤ 1 := by nlinarith only [hθ,ht]
  have hd : 4*𝜎 ≤ 9*(4*𝜃)^2 := by nlinarith only [hσ,sq_nonneg 𝜃]
  have hu : 4*𝜎 ≤ 1/4 := by nlinarith only [hθ,ht,hσ]
  have hh := edges_card hc (by positivity : 0 < 4*𝜎) hu hd
    (by linarith only [s.large] : 1 ≤ 4*𝜎*L)
  rw [show 9*(4*𝜃)^2 = (12*𝜃)^2 by ring,sqrt_sq (by positivity)] at hh
  refine (sum_le_sum fun k _ => radial_le hp k).trans ?_
  rw [sum_const,nsmul_eq_mul,show 9*(4*𝜃)^2 = (12*𝜃)^2 by ring]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (𝜎^2)⁻¹)).trans_eq
    (by field_simp; ring)

end Briar
end Moat
