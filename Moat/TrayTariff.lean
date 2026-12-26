module

public import Moat.TrayRange
public import Moat.PairLogArc

/-! # A uniform bound for the differentiated transverse row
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

open Moat.Shear Moat.PairLog
variable {α η e w r s : ℝ} {P k p q : Site L}
local notation "𝜂" => (e*α/10^9)

def rate (α σ w : ℝ) :=
  log (1/σ)/(π*α)+10^70/α*(((σ+w)/σ)^2*(1+log (1/α)))

theorem rate_pos (hα : 0 < α) (ha : α ≤ 1) (hs : 0 < σ) (hu : σ ≤ 1)
    (w : ℝ) : 0 ≤ rate α σ w := by
  have h₁ := log_nonneg ((one_le_div hα).mpr ha)
  have h₂ := log_nonneg ((one_le_div hs).mpr hu)
  unfold rate
  positivity

theorem charge_le (hs : 0 < σ) (hu : σ ≤ 1) (hα : 0 < α) (hr : α ≤ r) (ha : r ≤ 1)
    (hq : height q ≤ w) : price r σ σ q ≤ rate α σ w := by
  have ht := hα.trans_le hr
  have h₁ := log_nonneg ((one_le_div ht).mpr ha)
  have h₂ := log_nonneg ((one_le_div hs).mpr hu)
  have hh := (height_nonneg q).trans hq
  have hv : max σ (PairLog.radius σ q) = PairLog.radius σ q := max_eq_right (le_max_left ..)
  rw [PairLog.price,rate,PairLog.loss,hv,div_self (PairLog.radius_pos hs q).ne',log_one,add_zero,tax]
  have hp : log (1/r) ≤ log (1/α) := log_le_log (by positivity) (one_div_le_one_div_of_le hα hr)
  have hn := height_nonneg q
  have ha' := h₁.trans hp
  gcongr

theorem raw_row (hσ : 0 < σ) (hu : σ ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (he₀ : e*log (1/σ) ≤ 1) (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hα : 0 < α)
    (hw : σ ≤ w) (ht : 10^16*w ≤ α^2) (hq : height q ≤ w)
    (ha : ∃ o k l, Arc α 𝜂 σ o P k l) :
    ∑ p, propagator σ (P-p) p q ≤ rate α σ w * 𝑉 := by
  obtain ⟨o,k,l,hh⟩ := ha
  have hv := volume_pos L
  have ht' : 10^16*PairLog.radius σ q ≤ α^2 :=
    (mul_le_mul_of_nonneg_left (max_le hw hq) (by norm_num)).trans ht
  have h := (PairLog.arc hσ hu hσ hu he he' he₀ hs hm hm hα ht' hh).trans
    (charge_le hσ hu hα hh.2.2.2.2.2 (s_range _) hq)
  rw [row,div_le_iff₀ hv] at h
  refine le_trans (sum_le_sum fun p _ => ?_) h
  rw [PairLog.symmetric σ σ p]
  exact le_mul_of_one_le_left (by unfold propagator sumSq; positivity)
    (le_add_of_nonneg_right (by unfold tax Track.weight; positivity))

end Tray
end Moat
