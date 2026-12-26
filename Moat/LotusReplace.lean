module

public import Moat.LotusUniform

/-! # Unweighted replacement on the support of the four-leg input
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
open Moat.Spectral Moat.Chords Moat.Shear Moat.Pane
variable {L : ℕ} [NeZero L] {k u v z m j P K l : Site L}
    {X I M J E : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r a d w t b C H δ θ τ σ R : ℝ} {o : Bool} {Z W : Finset (Site L)}
    {μ : Site L → ℝ} {F : Site L → Site L → Site L → ℝ}
    {A : J → Site L → ℝ} {η : Site L → M → E}
    {Y : Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Wave X
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

variable {Q : Site L → Site L × Axial.Label L → E}
    {T : Site L → Site L → E}
local notation "𝛾" => ((-(8*a)*√a:ℝ):ℂ)
local notation "𝖋" => (fun m => 𝛾 * Fennel.coeff a W F k u m)
local notation "𝑷" => (Aster.window Z b θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

variable {U V G : Site L → Site L → Site L → E} {q : Site L → ℝ} {B : ℝ}
local notation "𝖁" => w^3 * 𝑽^2

variable {β : Transfer.Point → ℝ}
local notation "𝒮" => (Dill.sample w β o (Hyssop.sign o K) (k-K) u)
local notation "𝒮₀" => (Dill.sample w β o (Hyssop.sign o K))
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))

local notation "𝖒" => extract W F (standard W Y)
local notation "𝖎" => ideal w β o Y

theorem ideal_bound (h : Dill.Tame C β) (hw : 0 < w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (Y : 𝑲 → E) (o : Bool) :
    mass (ideal w β o Y) ≤ area C * (𝖁) * C^2 * ∑ K, ‖fourier Y K‖^2 := by
  refine uniform h.pos hw hh hl ?_ ?_
  · intro k u K hp
    refine Cumin.of_sample (o:=o) (i:=Hyssop.sign o K) h hw (fun he => hp ?_)
    rw [ideal,he,Complex.ofReal_zero,zero_smul]
  intro k u K
  rw [ideal,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)

theorem replace (h : Dill.Tame C β) (hw : 0 < w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (hd : δ ≤ 1) (hW : Frame (δ*w) W)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hp : ∀ k u v, ‖(Fennel.model W F Y-Cumin.ideal w β o Y) k u v‖ ≤
      H*‖fourier Y (k+u+v)‖) :
    mass (𝖒-𝖎) ≤ area C * (𝖁) * H^2 * ∑ K, ‖fourier Y K‖^2 := by
  have he (k u K : 𝑲) : k+u+(K-(k+u)) = K := by abel
  have eq (k u K : 𝑲) :
      (𝖒-𝖎) k u K = (Fennel.model W F Y-Cumin.ideal w β o Y) k u (K-(k+u)) := by
    simp only [Pi.sub_apply,project,Fennel.model,Cumin.ideal,ideal,he]
  refine uniform h.pos hw hh hl ?_ ?_
  · intro k u K hk
    rw [eq] at hk
    simpa only [he] using Cumin.support h hw hW hd hf hk
  intro k u K
  rw [eq]
  simpa only [he] using hp k u (K-(k+u))

end Lotus
end Moat
