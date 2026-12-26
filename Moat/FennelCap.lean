module

public import Moat.FennelFiber
public import Moat.DahliaBend

/-! # The size of a rescaled displacement matrix entry
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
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

local notation "𝓜" => (prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.PairLog
local notation "𝒜" => (1/(2*C))
local notation "𝒫" => (Dahlia.price (1/(2*C)))
local notation "𝑺" => (edges L (16*e^2) d)
local notation "𝑩" => (R*w)
local notation "𝛎" => (Dahlia.density w)

local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝒵" => (Dill.total W)
local notation "𝑮" => (√(propagator σ k u v))
local notation "𝒉" => (√(Dahlia.density w z))

def overhead (C δ H : ℝ) := H * C^2 * 11000000^2 * 1024 / δ^2

theorem overhead_pos (hH : 0 ≤ H) : 0 ≤ overhead C δ H := by
  unfold overhead
  positivity

omit [NeZero L] in
theorem rescale {p q u v t m : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hV : 0 < v)
    (hq : 0 < q) (ht : (δ*w)^2*v/1024 ≤ t^2) (hp : p^2 ≤ H*v*q^2)
    (hu : |u| ≤ C) (hm : |m| ≤ 11000000/(w^2*v)) :
    (p*(u/t)*m/q)^2 ≤ overhead C δ H * v / (w^2*v)^3 := by
  have h₁ : 0 < (δ*w)^2*v/1024 := by positivity
  have h₂ : 0 ≤ H*v*q^2 := (sq_nonneg _).trans hp
  have h₃ := pow_le_pow_left₀ (abs_nonneg u) hu 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg m) hm 2
  rw [sq_abs] at h₃ h₄
  rw [div_pow,mul_pow,mul_pow,div_pow]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul hp (div_le_div₀ (sq_nonneg C) h₃ h₁ ht) (by positivity) h₂)
    h₄ (sq_nonneg _) (mul_nonneg h₂ (by positivity))) (sq_nonneg _)) ?_
  unfold overhead
  exact le_of_eq (by field_simp)

theorem entry (hw : 0 < w) (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (hp : propagator σ k u v ≤ H*𝑽*𝛎 z) (hm : Law w μ) (hf : |F m k u| ≤ C) :
    ‖((𝑮*(F m k u / Dill.total 𝒬)*μ (u+v-z)/𝒉 : ℝ):ℂ)‖^2 ≤
      cap L w (overhead C δ H) := by
  have hz := Dahlia.density_pos hw z
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply rescale hw hδ (volume_pos L) (sqrt_pos.mpr hz) (Dill.total_sq hW) _ hf
  · rw [abs_of_nonneg (hm.pos _)]
    exact hm.size _
  rw [sq_sqrt (Lime.prop_pos ..),sq_sqrt hz.le]
  exact hp

end Fennel
end Moat
