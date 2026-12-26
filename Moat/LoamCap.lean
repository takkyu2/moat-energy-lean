module

public import Moat.LoamCut

/-! # A scale-independent envelope on the retained compact region
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loam
open Moat.Chords Moat.Shear Moat.Spectral Moat.Compass
variable {L : ℕ} [NeZero L] {k v P : Site L} {o : Bool}
    {α B w T t p r b σ η ρ δ e a : ℝ}
local notation "𝑉" => volume L

def cap (p : ℝ) :=
  π*10^70*((1+1/p)^2*(1+log (1/(p^6/2))+log (1/p^6)))/(π*(p^6/2))

theorem cap_pos (hp : 0 < p) (hp' : p ≤ 1) : 0 < cap p := by
  have hh := pow_le_one₀ hp.le hp' (n:=6)
  have h₁ := log_nonneg ((one_le_div (by positivity : 0 < p^6/2)).mpr (by linarith : p^6/2 ≤ 1))
  have h₂ := log_nonneg ((one_le_div (by positivity : 0 < p^6)).mpr hh)
  unfold cap
  positivity

omit [NeZero L] in
theorem base (hk : cut p w v) (α : ℝ) : p^6/2 ≤ transverseMin α v :=
  le_trans (div_le_div_of_nonneg_right (le_min (hk.1.1 false) (hk.1.1 true))
    (by norm_num : (0:ℝ) ≤ 2)) (le_max_right ..)

theorem inside (hp : 0 < p) (hp' : p ≤ 1) (hw : 0 < w) (hσ : 0 < σ)
    (hα : 0 < α) (hα' : α ≤ 1) (hk : cut p w v)
    (hj : transverseMin α v ≤ jacobian α (e*α/10^9) σ P) :
    Lime.envelope α e σ w P v ≤ cap p := by
  have ht := base hk α
  have hr := PairLog.radius_pos hσ v
  have h₁ := pow_le_one₀ hp.le hp' (n:=6)
  have h₂ : p^6*max w (PairLog.radius σ v) ≤ PairLog.radius σ v := by
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ p^6)]
    exact max_le (hk.2.trans (le_max_right ..)) (mul_le_of_le_one_left hr.le h₁)
  obtain ⟨ht₁,ht₂⟩ := transverseMin_pos hα hα' v
  have h₃ := Flux.loss_pos hw hσ ht₁ ht₂ v
  have h₄ : PairLog.loss (transverseMin α v) w (PairLog.radius σ v) ≤
      1+log (1/(p^6/2))+log (1/p^6) := by
    refine add_le_add (add_le_add le_rfl (log_le_log (by positivity)
      (one_div_le_one_div_of_le (by positivity) ht))) (log_le_log (by positivity) ?_)
    rw [div_le_div_iff₀ hr (by positivity),one_mul,mul_comm]
    exact h₂
  have ht₃ : PairLog.tax w v ≤ (1+1/p)^2 := by
    have hv := height_nonneg v
    refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hw).mpr ?_) _
    rw [add_mul,one_mul]
    exact add_le_add le_rfl hk.1.2
  refine div_le_div₀ ?_ (mul_le_mul_of_nonneg_left (mul_le_mul ht₃ h₄ h₃ (by positivity))
    (by positivity : 0 ≤ π*10^70)) (by positivity : 0 < π*(p^6/2))
    (mul_le_mul_of_nonneg_left (ht.trans hj) pi_pos.le)
  have := h₃.trans h₄
  positivity

end Loam
end Moat
