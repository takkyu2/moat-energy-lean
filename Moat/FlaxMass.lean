module

public import Moat.FlaxModel

/-! # Sum the synthesis error over the retained spectator shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑍" => (fun v => Lagoon.combine (fun o => target w o v) Y)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => model p w n Y
local notation "𝑯" => (w/n*𝑉)

def slice (n : ℝ) (U : Site L → Site L → E) (v : Site L) :=
  ∑ ζ, ‖((4*n:ℝ):ℂ) • U (ζ-v) v‖^2

theorem row (n : ℝ) (U : Site L → Site L → E) (v : Site L) :
    slice n U v = (4*n)^2*∑ P, ‖U P v‖^2 := by
  simp only [slice,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,←mul_sum]
  rw [show ∑ ζ, ‖U (ζ-v) v‖^2 = ∑ P, ‖U P v‖^2 from
    Equiv.sum_comp (Equiv.subRight v) (fun P => ‖U P v‖^2)]

theorem integrated (hn : 0 < n) (hw : 0 < w) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : 1 ≤ w*L) (he : 0 ≤ e) (h : ∀ v, 𝑶 v → slice n U v ≤ e*(n*𝑉)) :
    Lime.bill (Lime.mask 𝑶) U ≤ e/p*𝑯 := by
  have hv := volume_pos L
  have hk := one_le_div hp |>.mpr hp'
  have hl' : 1 ≤ 1/p*w*L := by
    rw [mul_assoc]
    exact hl.trans (le_mul_of_one_le_left (by linarith) hk)
  have hh := shell_card (by positivity : 0 ≤ 1/p*w) hl'
  have hm : ∀ v ∈ (univ : Finset (Site L)), v ∉ shell L (1/p*w) →
      ∑ P, Lime.mask 𝑶 P v * ‖U P v‖^2 = 0 := by
    intro v _ h₀
    have hh : ¬𝑶 v := fun h => h₀ (mem_shell.mpr h.1.2)
    simp [Lime.mask,hh]
  rw [Lime.bill,←sum_subset (subset_univ _) hm]
  have h₁ : ∀ v ∈ shell L (1/p*w), ∑ P, Lime.mask 𝑶 P v * ‖U P v‖^2 ≤ e*(n*𝑉)/(4*n)^2 := by
    intro v _
    by_cases h₀ : 𝑶 v
    · simp only [Lime.mask,ite_eq_left h₀,one_mul]
      rw [le_div_iff₀' (by positivity),←row]
      exact h v h₀
    simp only [Lime.mask,ite_eq_right h₀,zero_mul,sum_const_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h₁) (by positivity : 0 ≤ 2/𝑉)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ e*(n*𝑉)/(4*n)^2)) (by positivity : 0 ≤ 2/𝑉)).trans_eq (by field_simp;ring)

theorem mass (hn : 0 < n) (hw : 0 < w) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : 1 ≤ w*L) (hm : 𝑴 ≤ 2*(n*𝑉)) :
    Lime.bill (Lime.mask 𝑶) 𝑹 ≤ 4/p*𝑯 := by
  refine integrated hn hw hp hp' hl (by norm_num) ?_
  intro v hv
  unfold slice
  simp only [scaled hn hv]
  exact (bounded hp hv Y).trans (by linarith only [hm])

end Flax
end Moat
