module

public import Moat.Scales
public import Moat.VectorRadial

/-! # Counting the radial scales without logarithmic estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Refined
open Moat.Spectral Moat.Power Moat.Chords
variable {x : ℝ} {L : ℕ} [NeZero L] {N : ℕ} {ψ : Wave (Site L)}

omit [NeZero L] in
theorem reach (h : Small x) (a : ℕ) (ha : a ≤ 4000) :
    ∃ j : ℕ, 3 ≤ 4^j * x^a ∧ 4^j * x^a ≤ 12 ∧
      ((j:ℝ)+1)^2 ≤ 100000000/x^2 := by
  have hx := h.1
  have h₁ := h.one
  let p : ℕ := ⌈1/x⌉₊
  have hp : 1/x ≤ (p:ℝ) := Nat.le_ceil _
  have hp' : (p:ℝ) < 1/x + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₀ : 1/x ≤ (4:ℝ)^p := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ 3 by norm_num) p
    rw [show (1:ℝ)+3=4 by norm_num] at this
    linarith only [hp,this,Nat.cast_nonneg (α:=ℝ) p]
  have he : 3 ≤ (4:ℝ)^(p*a+1)*x^a := by
    have ht := one_le_pow₀ ((div_le_iff₀ hx).mp h₀) (n:=a)
    rw [pow_succ',pow_mul,mul_assoc,←mul_pow]
    linarith only [ht]
  have hex : ∃ j : ℕ, 3 ≤ (4:ℝ)^j*x^a := ⟨_,he⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_,?_⟩
  · have he' : ∀ j, Nat.find hex = j → 4^j*x^a ≤ 12 := by
      rintro (_ | j) hj
      · rw [pow_zero,one_mul]
        linarith only [pow_le_one₀ hx.le h₁ (n:=a)]
      have hn := not_le.mp (Nat.find_min hex (show j < Nat.find hex by omega))
      rw [pow_succ',mul_assoc]
      linarith only [hn]
    exact he' _ rfl
  · have ht : (Nat.find hex:ℝ) ≤ (p:ℝ)*a+1 := by exact_mod_cast Nat.find_min' hex he
    have hb : (Nat.find hex:ℝ) + 1 ≤ 10000/x := by
      have hi : 1 ≤ 1/x := (one_le_div hx).mpr h₁
      rw [show (10000:ℝ)/x=10000*(1/x) by ring]
      linarith only [ht,hi,hp',mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ 4000 by exact_mod_cast ha)
        (Nat.cast_nonneg (α:=ℝ) p)]
    exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)

end Refined
end Moat
