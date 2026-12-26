module

public import Moat.GinkgoFour

/-! # Move a three-annihilation test onto both high legs of a hard-core pair
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

variable [Nonempty I]

def transport (r : ℝ) (i : I) (f : 𝑲 → ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑿) (k u v : 𝑲) :=
  ((2/(L:ℝ):ℝ):ℂ) • ∑ l, (f l:ℂ) • raise
    (privateMode r i (fun x => conj (plane l x))) (B k u (l+v))

theorem lift (hr : 1 < r) (i : I) (f : 𝑲 → ℝ)
    (B : 𝑲 → 𝑲 → 𝑲 → 𝑿) (ψ : Wave 𝑲) :
    three r (transport r i f B) ψ = 2*four r (send (fun l _ => f l) B) ψ := by
  have h (k u v l : 𝑲) :
      lower (privateMode r i (fun x => conj (plane l x))) (record I r (PairLog.legs ψ k u v)) =
        record I r (legs ψ k u l v) := by
    rw [private_lower hr,swap ψ k u l v]
    rfl
  rw [three,PairLog.pairing,PairLog.total,four,pairing,total]
  have h₁ (k u : 𝑲) : (∑ v, ∑ l, f l *
      (⟪B k u (l+v),record I r (legs ψ k u l v)⟫_ℂ).re) =
      ∑ l, ∑ v, f l * (⟪B k u (l+v),record I r (legs ψ k u l v)⟫_ℂ).re :=
    sum_comm
  simp only [transport,send,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    sum_inner,raise_adj,h,Complex.re_sum]
  simp only [←Finset.mul_sum, h₁]
  ring

omit [Nonempty I] in
theorem second (r : ℝ) (f : 𝑲 → ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑿) (ψ : Wave 𝑲) :
    four r (send (fun _ l => f l) B) ψ = four r (send (fun l _ => f l) B) ψ := by
  unfold four pairing total send
  congr 2
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
  dsimp only
  rw [add_comm v l, swap ψ k u v l]

def both (f : 𝑲 → ℝ) (l v : 𝑲) := 1-f l-f v

theorem move (h : Fits .hard ψ) (hr : 1 < r) (i : I)
    (f : 𝑲 → ℝ) (B D : 𝑲 → 𝑲 → 𝑲 → 𝑿) :
    three r D ψ =
      three r (D-transport r i f B) ψ - four r (send (both f) B) ψ := by
  have h₁ : four r (send (both f) B) ψ =
      four r (send (fun _ _ => 1) B) ψ - four r (send (fun l _ => f l) B) ψ -
      four r (send (fun _ l => f l) B) ψ := by
    simp only [four,pairing,total,send,both,Complex.ofReal_sub,sub_smul,inner_sub_left,
      Complex.sub_re, sum_sub_distrib,sub_div]
  have h₂ : three r (D-transport r i f B) ψ = three r D ψ - three r (transport r i f B) ψ := by
    simp only [three,PairLog.pairing,PairLog.total,Pi.sub_apply,inner_sub_left,Complex.sub_re,
      sum_sub_distrib,sub_div]
  rw [h₁,contact h,second,h₂,lift hr]
  ring

end Ginkgo
end Moat
