module

public import Moat.LimeCycle
public import Moat.FluxSource

/-! # Exact three-leg cost above the artificial mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Anise
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝕆" => Flux.outgoing m

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem active (hk : ∀ k l v, F k l v ≠ 0 → σ^2 ≤ sumSq k l v)
    (h : triple F k l v ≠ 0) : σ^2 ≤ sumSq k l v := by
  by_contra! hh
  have h₁ : F k l v = 0 := Classical.byContradiction fun hn => hh.not_ge (hk _ _ _ hn)
  have h₂ : F l v k = 0 := Classical.byContradiction fun hn =>
    hh.not_ge ((hk _ _ _ hn).trans_eq (by unfold sumSq; ring))
  have h₃ : F v k l = 0 := Classical.byContradiction fun hn =>
    hh.not_ge ((hk _ _ _ hn).trans_eq (by unfold sumSq; ring))
  exact h (by simp [triple,h₁,h₂,h₃])

theorem exact_cost (hσ : 0 < σ) (hk : ∀ k l v, F k l v ≠ 0 → σ^2 ≤ sumSq k l v) :
    PairLog.weighted 0 σ F = amount σ F := by
  let G := fun k l v => propagator σ k l v ^2 * ‖triple F k l v‖^2
  have hg : ∀ k l v, G l v k = G k l v := by
    intro k l v
    unfold G
    rw [prop_rotate σ k l v,triple_rotate F k l v]
  have hv := volume_pos L
  have he : 𝑉^2 * total (fun k l v => ‖coefficient σ F k l v‖^2) =
      total (fun k l v => height k^2*G k l v) := by
    simp only [total,mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
    rw [coefficient,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,height,sq_abs]
    unfold G
    field_simp
  have ha : total (fun k l v => sumSq k l v*G k l v) =
      total (fun k l v => ‖triple F k l v‖^2 * propagator σ k l v) := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
    by_cases hn : triple F k l v = 0
    · simp [G,hn]
    have ht := active hk hn
    have hp := (sq_pos_of_pos hσ).trans_le ht
    dsimp only [G,propagator]
    rw [max_eq_right ht]
    field_simp
  simp only [PairLog.weighted,zero_mul,add_zero,one_mul]
  rw [amount,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  linarith only [he,distribute hg,ha]

end Anise
end Moat
