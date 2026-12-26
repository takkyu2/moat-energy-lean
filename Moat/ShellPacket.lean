module

public import Moat.ShellCalibration

/-! # All moments of a normalized scattering packet with column repair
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

open Tube Contour
variable {β m F A₀ : ℝ}

theorem packet (s : Scatter.Range B r K δ C ε U h D)
    (hr : 1/2 ≤ r) (hK : r*π ≤ ∫ z in Atlas.cut K, Atlas.profile z)
    (hL : r*L ≤ 2*log (r^2*D/h)) (hl : 4*π ≤ r^4*L)
    (ht : 0 ≤ t) (ht' : t^2 = N*L*w^2) (hw : 0 < w) (hi : 0 < I)
    (hv : volume B * (w*I) ≤ ∑ p : Site B, Scatter.weight δ U w p)
    (hF : Scatter.ceiling δ/(w*I) ≤ F)
    (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1)
    (hm : ∀ p, b p ≤ M/volume B) (hh : ∀ p, b p ≠ 0 → Low δ h p)
    (hn : 0 ≤ m) (hc : m*(10/(B*h)) ≤ M/volume B)
    (hcol : ∀ i : ZMod B, (∑ j, Scatter.weight δ U w (i,j)) ≤ m*(volume B*(w*I)))
    (h₁ : M ≤ A₀) (h₂ : F ≤ A₀) (h₃ : 4/h^2 ≤ A₀) :
    ∃ (f : Site B → ℝ) (T : Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Full Ω T ∧ located Ω h D T ∧
      first f ≤ t^4*F ∧
      second T ≤ sizeBound t (t^4*F) M (4/h^2) ∧
      first (Moss.absolute T) ≤ 144*A₀*t^6 ∧
      first (Duet.residual t f T) ≤ 24*M*t^6 ∧
      joint Ω N f T ≤ t^4*(N*w^2/r^4)/(w*I) + 6*(M*(t^6*(4*cap C))) ∧
      joint Ω N (push f) (lift Ω T) ≤ cap C * D^2 * joint Ω N f T := by
  let f := scaled t (Scatter.weight (B:=B) δ U w)
  have h₀ := volume_pos B
  have hf : ∀ p, 0 ≤ f p := scaled_pos _ (positive _ _ _)
  have hs : ∑ p, f p = t^2 := scaled_sum _ ((mul_pos h₀ (mul_pos hw hi)).trans_le hv)
  have hf' (p) (hp : f p ≠ 0) : Low δ U p := support (scaled_support hp)
  have hz (p) (hp : f p ≠ 0) := s.enough_inner hr hK (hf' p hp) hL hl
  have hsum (p) (hp : f p ≠ 0) := prob_sum (h₀.trans_le (hz p hp))
  have ha := assign_nonneg ht hf (prob_nonneg C U h D)
  have hrow := assign_row hsum t
  have hsize : first f ≤ t^4*F := by
    refine (scaled_first (positive _ _ _) (capped s.axis U hw) (ceiling_pos s.axis).le
      (mul_pos hw hi) hv t).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have htail := s.residual_row ht hf (scaled_column hcol hn (mul_pos hw hi) hv t) hn hz hc
  have hmax : M/volume B ≤ A₀/volume B := div_le_div_of_nonneg_right h₁ h₀.le
  refine ⟨f,Weave.kernel Ω t b f πₛ,scaled_sym t (Scatter.even s.even δ U w),hs,kernel_sym ..,
    (belongs s hf' hh).1,hsize,?_,?_,?_,?_,bend s hf' hh⟩
  · have he := size_bound Ω ht hf hs hb hb' hm hsize
      (by positivity : 0 ≤ 4/h^2) (fun p hp => s.mass (hz p hp))
    rwa [mul_div_cancel₀ _ h₀.ne'] at he
  · have htotal : ∑ p, row (assign t f πₛ) p = t^3 := by simp_rw [hrow,←mul_sum,hs];ring
    have hsmall (p) : row (assign t f πₛ) p ≤ A₀/volume B*t^3 := by
      rw [hrow]
      have hcap := (capped_normalized s.axis hw hi hv p).trans
        (div_le_div_of_nonneg_right (hF.trans h₂) h₀.le)
      have he : f p = t^2 * scaled 1 (Scatter.weight δ U w) p := by simp [f,scaled,mul_div_assoc]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (sq_nonneg t))
        ht).trans_eq (by ring)
    have he := abs_repair ha hb hb' htotal (fun p => (hm p).trans hmax) hsmall
      (fun p => (column_tip s ht hf hs hz p).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h₃ h₀.le) (by positivity)))
      (fun p => (htail p).trans (mul_le_mul_of_nonneg_right hmax (by positivity)))
    rwa [mul_div_cancel₀ _ h₀.ne'] at he
  · have he := residual_bound ha hb hb' hm hrow hs htail
    rwa [mul_div_cancel₀ _ h₀.ne'] at he
  · have he := repair_expense (N:=N) ht hf hs hb hb' hm (v:=height C)
      (fun k => by unfold height; positivity) (s.column_bound (fun p hp => (hh p hp).2))
      (fun p hp => s.height_moment (hz p hp)) (s.separated hf') (prob_nonneg C U h D)
    rw [mul_div_cancel₀ _ h₀.ne'] at he
    exact he.trans (add_le_add (tune_sum s hr hK hL hl hw ht' hi hv) le_rfl)

end LogShell
end Moat
