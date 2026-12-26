module

public import Moat.TrayInverse

/-! # Local bounds for the clipped kinetic coefficient on and off its support
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

open Moat.Atlas
variable {ρ : Index L → Site L} {v : Index L}
local notation "𝒮" => (fun x : Index L => PairLog.sumSq (last x) (kp x) (kq x))

def transfer (σ : ℝ) (M : Index L → I → ℝ) (x : Index L) (i : I) :=
  g (momentum (last x))/𝑉 * PairLog.propagator σ (last x) (kp x) (kq x) * M x i

def premium (n : ℕ) := 4^n*factorCost n

theorem premium_pos (n : ℕ) : 0 < premium n := mul_pos (by positivity) (factorCost_pos _)

def Cut (σ : ℝ) (M : Index L → I → ℝ) := ∀ y, M y ≠ 0 → σ^2 ≤ 𝒮 y

theorem propagate {M : Index L → I → ℝ} (hd : 0 < d) (hs : step L ≤ d)
    (hσ : step L/d ≤ σ) (ht : 32*n*step L ≤ σ) (hc : Cut σ M)
    (h : At d (Ball B) n M x) :
    At d (Ball (premium n*B/𝑉^2 * PairLog.propagator σ (last x) (kp x) (kq x))) n
      (transfer σ M) x := by
  by_cases hl : ∃ v, Reach n x v ∧ M v ≠ 0
  · obtain ⟨v,hv,he⟩ := hl
    have h₁ := factor hd hs hσ ht hv (hc v he)
    refine (((h₁.factor h).scale_vector (1/𝑉)).ball_up ?_).congr ?_
    · exact le_of_eq (by simp only [premium,levelSq,PairLog.propagator];ring)
    intro y _
    funext i
    by_cases hm : M y = 0
    · simp [transfer,hm]
    simp only [transfer,dispersion,PairLog.propagator,max_eq_right (hc y hm)]
    ring
  have hb := ball_pos h
  have hp := premium_pos n
  refine At.vanish ?_ ?_ d
  · simp only [Ball,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    unfold PairLog.propagator PairLog.sumSq
    positivity
  intro y hy
  have hm : M y = 0 := by by_contra hn;exact hl ⟨y,hy,hn⟩
  funext i
  simp only [transfer,hm,Pi.zero_apply,mul_zero]

end Tray
end Moat
