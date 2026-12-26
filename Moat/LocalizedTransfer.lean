module

public import Moat.PhaseVolume

/-! # Transfer with an independent commutator and normal-term bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Localized
open Moat.Dual Moat.Spectral

variable {L : ℕ} [NeZero L] {I J X A : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype A]


variable {T : Family L Unit I} {ψ : Wave (Site L)}
    {p f : Site L → ℝ} {D : ℝ}

def view (T : Family L Unit I) (ψ : Wave (Site L)) := fun x i => T x () i (dyed ψ)

theorem safe (h : Free T) (g : I → Site L → ℝ) :
    Safe (fun x i => T x () i) (frequencies g) := by
  constructor
  · intro x φ
    simpa only [Fintype.sum_unique,one_mul] using h.1 x φ
  exact fun x i y j => h.2 x () i (packet (g j) y)

theorem view_bound (h : Free T) (hu : ‖ψ‖ = 1) (x : Site L) :
    ∑ i, ‖view T ψ x i‖^2 ≤ 1 := by
  simpa only [Fintype.sum_unique,dyed,Color.split_norm (Color.flat_valid Bool (Site L)),
    hu,one_mul,one_pow,view] using h.1 x (dyed ψ)

def line (T : Family L Unit I) (ψ : Wave (Site L))
    (f : Site L → ℝ) (g : I → Site L → ℝ) :=
  ∑ i, bill (Spectral.atom ψ (fun x => T x () i)) (rank f (g i))

theorem line_eq (T : Family L Unit I) (ψ : Wave (Site L))
    (f : Site L → ℝ) (g : I → Site L → ℝ) :
    line T ψ f g =
      ∑ x, (⟪output (frequencies g) (view T ψ) x,dyed (lower (packet f x) ψ)⟫_ℂ).re := by
  simp only [line,bill_rank,output,frequencies,copy,packets,view,dyed,sum_inner,raise_adj,
    Color.flat_erase,Complex.re_sum]
  rw [sum_comm]

theorem line_CS (T : Family L Unit I) (ψ : Wave (Site L)) (g : I → Site L → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hf : ∀ k, f k ≠ 0 → 1 ≤ p k) :
    (line T ψ f g)^2 ≤
      energyForm (packet p) (output (frequencies g) (view T ψ)) * Spectral.mass ψ f := by
  rw [line_eq]
  exact first_CS ψ hp hf _

theorem line_cost (h : Free T) (g : I → Site L → ℝ)
    (hK : Coupling (packet p) D) (ψ : Wave (Site L)) :
    energyForm (packet p) (output (frequencies g) (view T ψ)) ≤
      commForm (packet p) (frequencies g) (view T ψ) +
        D * ∑ i, Spectral.mass ψ (g i) := by
  have he := normal_order (safe h g) hK (dyed ψ)
  simpa only [frequencies,copy,dyed,Color.flat_erase,
    Color.split_norm (Color.flat_valid Bool (Site L)),←packet_D,Dual.D] using! he

omit [NeZero L] in
theorem cross_sum (a b c : J → ℝ) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, a j ^ 2 ≤ b j * c j) :
    (∑ j, a j)^2 ≤ (∑ j, b j) * ∑ j, c j := by
  have hh (j : J) : |a j| ≤ √(b j) * √(c j) := by
    rw [←sqrt_mul (hb j),le_sqrt (abs_nonneg _) (mul_nonneg (hb j) (hc j)),sq_abs]
    exact h j
  rw [←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun j _ => hh j)) 2).trans ?_
  simpa only [sq_sqrt (hb _),sq_sqrt (hc _)] using
    sum_mul_sq_le_sq_mul_sq univ (fun j => √(b j)) (fun j => √(c j))

/-- A test with an arbitrary finite sum of rank-one factors. The first masks
are reproduced by positive weights, with a bound on the absolute column sums
of the kernels. Only the normal term pays those column sums. -/
theorem projected (h : Free T) (hu : ‖ψ‖ = 1)
    {f p : J → Site L → ℝ} {g : J → I → Site L → ℝ} {C : ℝ}
    (hp : ∀ l k, 0 ≤ p l k) (hf : ∀ l k, f l k ≠ 0 → 1 ≤ p l k)
    (hK : ∀ l, Coupling (packet (p l)) D) (hc : 0 ≤ C) (hC : ∀ P, phaseVolume p g P ≤ C) :
    (∑ l, line T ψ (f l) (g l))^2 ≤
      (2*C + D * ∑ l, ∑ i, Spectral.mass ψ (g l i)) * ∑ l, Spectral.mass ψ (f l) := by
  have ha (l : J) :
      0 ≤ energyForm (packet (p l)) (output (frequencies (g l)) (view T ψ)) := by
    rw [energy_packet]
    exact sum_nonneg fun k _ => mul_nonneg (hp _ _) (sq_nonneg _)
  refine (cross_sum _ _ _ ha (fun l => mass_nonneg ..) (fun l =>
    line_CS T ψ (g l) (hp l) (hf l))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => mass_nonneg ..)
  refine (sum_le_sum fun l _ => line_cost h (g l) (hK l) ψ).trans ?_
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add (comm_budget hp (view_bound h hu) hc hC) le_rfl

end Localized
end Moat
