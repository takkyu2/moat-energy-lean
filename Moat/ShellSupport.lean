module

public import Moat.ShellPositive

/-! # The smeared column stays in its own logarithmic window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

open Scatter Atlas
variable {r K δ C ε U h D L M I W : ℝ}

local notation "Ω" => Duet.tip B
local notation "πₛ" => prob (B:=B) C U h D
local notation "Tₛ" => Weave.kernel Ω t b f πₛ

def cap (C : ℝ) := 6+(2+C)^2

theorem cap_pos (C : ℝ) : 0 < cap C := by unfold cap;positivity

omit [NeZero B] in
theorem swept_band (h : ∀ p q, A p q ≠ 0 → toll Q Weave.dispersion p q ≤ a)
    (ht : sweep Q A p q ≠ 0) : Weave.dispersion (last Q p q) ≤ a := by
  by_contra hn
  have he (u v : Site B)
      (hu : last Q p q = u ∨ last Q p q = v ∨ last Q p q = last Q u v) :
      A u v = 0 := by
    by_contra hz
    apply hn
    refine le_trans ?_ (h u v hz)
    rcases hu with ha|ha|ha <;> rw [ha,toll] <;> unfold Weave.dispersion <;>
      linarith only [sq_nonneg (Duet.band u),sq_nonneg (Duet.band v),sq_nonneg (Duet.band (last Q u v))]
  apply ht
  rw [sweep,he p q (Or.inr (Or.inr rfl)),he q p (Or.inr (Or.inr (swap Q p q))),
    he p _ (Or.inr (Or.inl rfl)),he _ p (Or.inl rfl),
    he q _ (Or.inr (Or.inl rfl)),he _ q (Or.inl rfl)]
  ring

variable (s : Scatter.Range B r K δ C ε U h D)
include s

theorem layout (hf : ∀ p, f p ≠ 0 → Low δ U p) (hb : ∀ p, b p ≠ 0 → Low δ h p)
    (p k : Site B) (hn : (assign t f πₛ - Weave.spread b (assign t f πₛ)) p k ≠ 0) :
    mark h D p k (last Ω p k) ∧ toll Ω Weave.dispersion p k ≤ cap C * D^2 := by
  have hu : U ≤ h := s.low.trans (mul_le_of_le_one_left s.hpos.le (by linarith [s.tol']))
  have hh : Low δ h p ∧ ∃ q, πₛ q k ≠ 0 := by
    by_cases he : assign t f πₛ p k = 0
    · have hz : Weave.spread b (assign t f πₛ) p k ≠ 0 := fun h => hn (by simp [he,h])
      rw [Weave.spread] at hz
      obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
      exact ⟨hb p (left_ne_zero_of_mul hz),q,right_ne_zero_of_mul hq⟩
    have hp := hf p (right_ne_zero_of_mul (left_ne_zero_of_mul he))
    exact ⟨⟨hp.1,hp.2.trans hu⟩,p,right_ne_zero_of_mul he⟩
  obtain ⟨hp,q,hq⟩ := hh
  obtain ⟨h₁,h₂,h₃,_⟩ := allowed_of_ne hq
  have hx := h₃.trans (s.strip h₂)
  have hv := head_jac s.box (k-Ω).1 (k-Ω).2
  have hm := other_jac s.even p (k-Ω).1 (k-Ω).2
  unfold other at hm
  rw [at_head] at hv hm
  refine ⟨⟨h₁,h₂,by linarith [hp.1,s.axis],by linarith [hp.1,s.axis]⟩,
    (s.toll_bound hq hp.2).trans ?_⟩
  have hz := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hz
  exact mul_le_mul_of_nonneg_left hz (cap_pos C).le

theorem belongs (hf : ∀ p, f p ≠ 0 → Low δ U p) (hb : ∀ p, b p ≠ 0 → Low δ h p)
    :
    located Ω h D Tₛ ∧
      ∀ p q, Tₛ p q ≠ 0 → Weave.dispersion (last Ω p q) ≤ cap C * D^2 :=
  ⟨locate fun p q hn => (layout s hf hb p q hn).1,
    fun _ _ ht => swept_band (fun p q hn => (layout s hf hb p q hn).2) ht⟩

end LogShell
end Moat
