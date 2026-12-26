module

public import Moat.PeonyPartner

/-! # A volume bound for any bounded integrand on the recoil support
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Peony




open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q : Momentum} {a b c r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑸" => arc e (Prod.fst u)
local notation "𝒁" => 2*Offset.value w P*Offset.value w (other P j)
local notation "𝑨" => Cove.denom w j P
local notation "𝒚" => (D,u)


local notation "𝑫" => Offset.endpoint w d
local notation "𝑭" => Far (p^6) (1/p) w
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))

variable {β : Transfer.Point → ℝ}
local notation "𝑩" => β (Dill.point w j P)
local notation "𝑬" => β (Transfer.atArc e (D,u))
local notation "𝒁₀" => (mix (Offset.value w P) (Offset.value w (other P j)))
local notation "𝑪" => (cost (momentum P))
local notation "𝒞" => (cost 𝑸)
local notation "𝒜" => (a₀ D 𝑸 (Prod.snd u))
local notation "𝑹" => (J 𝑸 / J (Ribbon.point e w u))
set_option maxHeartbeats 800000

variable {B₀ : ℝ}
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)

theorem size (hb : Dill.Tame C β) (hw : 0 < w) (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (he : 0 ≤ B₀) (hf : ∀ j P, W j P ≠ 0 → β (Dill.point w j P) ≠ 0)
    (hg : ∀ j P, W j P ≤ B₀) :
    Offset.avg w W ≤ Lotus.area C * B₀ := by
  have hC := hb.pos
  have hv := volume_pos L
  let S := Fennel.ball 𝑱₀ (0:Site L) ×ˢ shell L 𝑽₀
  have ha : (∑ j, ∑ u, W j u) = ∑ y ∈ S, W y.1 y.2 := by
    rw [sum_subset (subset_univ S) (by
      rintro ⟨j,u⟩ _ h
      change W j u = 0
      by_contra hp
      have hr : Dill.sample w β false false j u ≠ 0 := hf _ _ hp
      have hj := Dill.short hb hw hr
      have hu := (Dill.radial hb hw hr).2
      exact h (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by linarith only [hj,mul_pos hC hw]⟩,
        mem_shell.mpr (hu.trans (by linarith only [mul_pos hC hw]))⟩))]
    exact (Fintype.sum_prod_type (fun y : Site L × Site L => W y.1 y.2)).symm
  rw [Offset.avg,ha,div_le_iff₀ (by positivity)]
  refine (sum_le_sum (g:=fun _ => B₀) fun _ _ => hg _ _).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Lotus.size hC hw hh hl 0) he).trans_eq (by ring)

theorem score_max (hb : Dill.Tame C β) (hw : 0 < w) (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) :
    Lotus.score L C w β ≤ Lotus.area C * C^3 := by
  have hC := hb.pos
  refine size (W:=fun j u => Oat.principal C false u * β (Dill.point w j u)^2)
    hb hw hh hl (by positivity) (fun j u hn hz => ?_) (fun j u => ?_)
  · simp [hz] at hn
  have hi := pow_le_pow_left₀ (abs_nonneg _) (hb.bound (Dill.point w j u)) 2
  rw [sq_abs] at hi
  exact (mul_le_mul (Oat.positive hC false u).2 hi (sq_nonneg _) hC.le).trans_eq (by ring)

end Peony
end Moat
