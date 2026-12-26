module

public import Moat.KelpGate
public import Moat.KelpStencil
public import Moat.SaffronPropagate

/-! # Local four-body differences paid by a finite sum of shifted costs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Kelp

open Moat.Chords Moat.Spectral Moat.Atlas Moat.Saffron
open Moat.Tray (Ball Sq)
variable {L : ℕ} [NeZero L] {k u l v m P K z : Site L} {o : Bool}
    {C D w t r a b h θ δ x₀ α B σ R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Verbena.Index L
local notation "𝑬" => Verbena.Step
local notation "𝜇" => Fennel.kernel L w
variable {ρ χ τ ν : Verbena.Index L → Site L} {x y : Verbena.Index L}
    {H : Axial.Label L → Site L → ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 6000

open Moat.Verbena (last)
local notation "𝑫" => (fun m => Dill.blend (Cloud.part L t) 12 (Dill.raw C w θ β o m))
local notation "𝑨" => (𝑲 × 𝑱)
variable {Q : Site L → Site L × Axial.Label L → E}

variable {A : Family L} {G : Verbena.Index L → Site L → ℝ}
local notation "𝒀" => Skein.Index L
local notation "𝝨" => (fun x : 𝑿 => Ginkgo.square (last x) (second x) (third x) (fourth x))

local notation "𝒂" => (3*(L:ℝ)*𝑽)
local notation "𝑴" => (fun z : 𝑿 => max (σ^2) (𝝨 z))
local notation "𝒅" => (fun y j => arrange A y (m,j))

theorem energy_move (hσ : 0 < σ) (ht : 32*n*step L ≤ σ)
    (hy : Reach 𝑬 n x y) : energy σ x ≤ 3*energy σ y := by
  have h : 𝑴 y ≤ 3*𝑴 x := by
    have h₁ : σ^2 ≤ 𝑴 x := le_max_left ..
    have h₂ : 𝝨 x ≤ 𝑴 x := le_max_right ..
    have h₃ := (Saffron.compare (last_good L).1 (second_good L).1 (third_good L).1
      (fourth_good L).1 ht hy).2
    exact max_le (by linarith only [h₁,sq_nonneg σ]) (by linarith only [h₁,h₂,h₃,sq_nonneg σ])
  have h₁ : 0 < 𝑴 x := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have h₂ : 0 < 𝑴 y := lt_of_lt_of_le (by positivity) (le_max_left ..)
  change (𝑴 x)⁻¹ ≤ 3*(𝑴 y)⁻¹
  field_simp
  exact h.trans_eq (mul_comm ..)

def charge (L n : ℕ) (B : ℝ) := 3*(Tray.premium n*B/(3*(L:ℝ)*volume L)^2)

def Allow (σ B : ℝ) (A : Family L) (n : ℕ) (x : 𝑿) (m : 𝑲) (v : 𝑱 → ℝ) :=
  Ball (charge L n B*expand (mass σ A) n x m) v ∧
    (v ≠ 0 → 1 ≤ expand (flare A) n x m)

theorem column (hd : 0 < d) (hs : step L ≤ d) (hσ : 0 < σ)
    (hs' : step L/d ≤ σ) (ht : 32*n*step L ≤ σ)
    (hc : ∀ K k u i, A K k u i ≠ 0 → σ ≤ height u)
    (hm : At 𝑬 d (Ball B) n 𝒅 x) :
    At 𝑬 d (Allow σ B A n x m) n (fun y j => symbol σ A y (m,j)) x := by
  have hb := ball_pos hm
  have hp := Tray.premium_pos n
  by_cases hl : ∃ y, Reach 𝑬 n x y ∧ 𝒅 y ≠ 0
  · obtain ⟨y,hy,he⟩ := hl
    have h₀ : 1 ≤ flare A y m := by
      by_contra hn
      apply he
      funext j
      exact by_contra fun h => hn ((guard A y m j).2 h)
    have h₁ := h₀.trans (reachable (flare_pos A) hy m)
    have h₂ : energy σ x ≤ 3*expand (mass σ A) n x m := by
      refine (energy_move hσ ht hy).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact (le_mul_of_one_le_right (Ginkgo.prop_pos hσ ..).le h₀).trans
        (reachable (mass_pos hσ A) hy m)
    have hf := propagate (last_good L).1 (second_good L).1 (third_good L).1
      (fourth_good L).1 hd hs hs' ht (fun _ he => narrow hc hσ he) hm
    have he₁ : Tray.premium n*B/𝒂^2 * energy σ x ≤ charge L n B*expand (mass σ A) n x m :=
      (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by unfold charge;ring)
    exact (hf.ball_up he₁).mono fun _ h => ⟨h,fun _ => h₁⟩
  refine At.vanish ⟨?_,fun h => (h rfl).elim⟩ ?_ d
  swap
  · have h₁ := expand_pos (mass_pos hσ A) n x m
    simp only [Ball,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,charge]
    positivity
  intro y hy
  have he : 𝒅 y = 0 := by by_contra hn;exact hl ⟨y,hy,hn⟩
  funext j
  exact mul_eq_zero_of_right _ (congrFun he j)

end Kelp
end Moat
