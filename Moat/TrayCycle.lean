module

public import Moat.TrayTariff
public import Moat.Counting

/-! # A fixed-total-momentum phase sum and its exact cyclic symmetry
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

def supports (α η σ w : ℝ) (P q : Site L) :=
  q ∈ shell L w ∧ ∃ o k p, Arc α η σ o P k p

def gate (α η σ w : ℝ) (P q : Site L) := if supports α η σ w P q then (1:ℝ) else 0

def amount (α η σ w : ℝ) (k p q : Site L) :=
  gate α η σ w (k+p) q * propagator σ k p q

theorem total_gate (hσ : 0 < σ) (hu : σ ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (he₀ : e*log (1/σ) ≤ 1) (hs : step L ≤ e*σ) (hm : 1 ≤ σ*L) (hα : 0 < α) (ha : α ≤ 1)
    (hw : σ ≤ w) (ht : 10^16*w ≤ α^2) (z : Site L) :
    ∑ p, ∑ q, amount α 𝜂 σ w (z-(p+q)) p q ≤ 8*w*rate α σ w*𝑉^2 := by
  have hv := volume_pos L
  have hr := rate_pos hα ha hσ hu w
  have hw' := hσ.trans_le hw
  have hl := hm.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _))
  rw [sum_comm]
  have heq (q : Site L) : (∑ p, amount α 𝜂 σ w (z-(p+q)) p q) ≤
      if q ∈ shell L w then rate α σ w*𝑉 else 0 := by
    have h₀ (p : Site L) : z-(p+q)+p = z-q := by abel
    simp only [amount,h₀,←mul_sum,gate]
    split
    next hh =>
      rw [one_mul,if_pos hh.1]
      have shiftEq (p : Site L) : z-(p+q) = z-q-p := by abel
      simp_rw [shiftEq]
      exact raw_row hσ hu he he' he₀ hs hm hα hw ht (mem_shell.mp hh.1) hh.2
    rw [zero_mul]
    split <;> positivity
  refine (sum_le_sum fun q _ => heq q).trans ?_
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (shell_card hw'.le hl) (by positivity)).trans_eq (by ring)

theorem cycle (z : Site L) (A : Site L → Site L → Site L → ℝ) :
    ∑ p, ∑ q, A p q (z-(p+q)) = ∑ p, ∑ q, A (z-(p+q)) p q := by
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft (z-p)) _ _ fun q => ?_
  change A q p (z-(q+p)) = A (z-(p+(z-p-q))) p (z-p-q)
  congr 1 <;> abel

theorem cyclic_sum (z : Site L) (A : Site L → Site L → Site L → ℝ) :
    ∑ p, ∑ q, A q (z-(p+q)) p = ∑ p, ∑ q, A (z-(p+q)) p q :=
  (cycle z (fun k p q => A p q k)).trans (cycle z A)

end Tray
end Moat
