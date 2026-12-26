module

public import Moat.NettleDual

/-! # A single occupied site in the isometric record
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Nettle
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
open Moat.Mirror Moat.Aegis
variable {I : Type} [Fintype I] [Nonempty I] {r A B E : ℝ}
    {F : Finset (Site L)} {D : Site L → Wave (Site L)}
local notation "𝒀" => Wave (Space I 𝑲)
variable {W : Site L → Wave (Space I (Site L))}
local notation "𝔅" => (∑ x, ‖D x‖^2)
local notation "𝔇" => (fun x => record I r (D x))
local notation "𝑯₀" => main I r (∅ : Finset 𝑲)
local notation "𝑹" => record I r
theorem full_lower (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r)
    (x : 𝑲) (φ : 𝑿) :
    lower (main I r ∅ x) (record I r φ) = record I r (ann x φ) := by
  rw [main_lower I hr]
  congr 1
  simp only [Spectral.packet_apply,Aegis.high,notMem_empty,ite_false,Complex.ofReal_one,one_mul,
    mode_apply]
  exact synthesis (fun i => ann i φ) x

omit [NeZero L] in
theorem occupied_norm (hφ : Fits .hard φ) (hc : HC.empty x φ = 0) :
    ‖ann x φ‖ = ‖φ‖ := by
  exact le_antisymm (HC.ann_norm hφ _) (le_of_sq_le_sq (by
    simpa only [occupied_apply,hc,sub_zero] using occupied_sq x φ) (norm_nonneg _))

theorem gap (I : Type) [Fintype I] [Nonempty I] (hr : 1 < r)
    (hφ : Fits .hard φ) (hc : HC.empty x φ = 0) :
    ‖record I r φ - raise (main I r ∅ x) (record I r (ann x φ))‖^2 = (r-1)*‖φ‖^2 := by
  have hw : weight (main I r (∅ : Finset 𝑲) x) = r := by
    have h := main_gram I hr (∅ : Finset 𝑲) x x
    rw [overlap_self,ite_eq_left rfl] at h
    exact Complex.ofReal_injective h
  rw [norm_sub_sq (𝕜:=ℂ),raise_norm_sq,hw,←lower_adj,full_lower I hr,full_lower I hr,
    inner_self_eq_norm_sq,preserve I hr,preserve I hr,hφ.kill,map_zero,norm_zero,occupied_norm hφ hc]
  ring

theorem point (hr : 1 < r) (hφ : Fits .hard φ) (hc : HC.empty x φ = 0) (v : 𝒀) :
    |(⟪v,𝑹 φ⟫_ℂ).re| ≤ (‖lower (𝑯₀ x) v‖+√(r-1)*‖v‖)*‖φ‖ := by
  let w := raise (𝑯₀ x) (𝑹 (ann x φ))
  have hg : ‖𝑹 φ-w‖ = √(r-1)*‖φ‖ := by
    rw [←sqrt_sq (norm_nonneg (𝑹 φ-w)),gap I hr hφ hc,
      Real.sqrt_mul (sub_nonneg.mpr hr.le),sqrt_sq (norm_nonneg _)]
  have h₁ := (Complex.abs_re_le_norm ⟪v,𝑹 φ-w⟫_ℂ).trans (norm_inner_le_norm ..)
  have h₂ := (Complex.abs_re_le_norm ⟪lower (𝑯₀ x) v,𝑹 (ann x φ)⟫_ℂ).trans (norm_inner_le_norm ..)
  rw [lower_adj,preserve I hr,occupied_norm hφ hc] at h₂
  rw [hg,inner_sub_right,Complex.sub_re] at h₁
  have hb := (abs_add_le ((⟪v,𝑹 φ⟫_ℂ).re-(⟪v,w⟫_ℂ).re) (⟪v,w⟫_ℂ).re).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at hb
  exact hb.trans_eq (by ring)

end Nettle
end Moat
