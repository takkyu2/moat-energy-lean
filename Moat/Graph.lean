module

public import Moat.Nearby

/-! # A two-body concentration inequality for arbitrary local windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace LocalTest
open Moat.Dual

variable {X I : Type} [Fintype X] [Fintype I]

def outside (R : I → Finset I) (m : I → I → ℝ) :=
  ∑ i, ∑ j ∈ univ \ R i, m i j

def self (b : Finset I) (m : I → I → ℝ) := ∑ i ∈ b, m i i

theorem row_restrict {g : I → ℝ} (hg : ∀ i, 0 ≤ g i) (s : Finset I) :
    ∑ i ∈ s, g i ≤ ∑ i, g i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hg _)

theorem difference (s : Finset I) (R : I → Finset I) (m m' : I → I → ℝ) :
    (∑ i ∈ s, ∑ j ∈ R i, m i j) ≤
      (∑ i ∈ s, ∑ j ∈ R i, m' i j) + ∑ i, ∑ j, |m i j - m' i j| := by
  rw [←sub_le_iff_le_add',←sum_sub_distrib]
  refine le_trans ?_ (row_restrict (g := fun i => ∑ j, |m i j - m' i j|)
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) s)
  refine sum_le_sum fun i _ => ?_
  rw [←sum_sub_distrib]
  exact (sum_le_sum fun _ _ => le_abs_self _).trans (row_restrict (fun _ => abs_nonneg _) _)

variable {R : I → Finset I} {s b : Finset I} {K : ℝ}

omit [Fintype I] in
theorem graph_cost (hr : ∀ i j, j ∈ R i ↔ i ∈ R j) (hk : ∀ i, ((R i).card:ℝ) ≤ K)
    (hs : s ⊆ b) (hb : ∀ i ∈ s, R i ⊆ b) {g : I → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hk' : 0 ≤ K) :
    (∑ i ∈ s, ∑ j ∈ R i, (g i + g j)) ≤ 2*K * ∑ i ∈ b, g i := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  have ha (t : Finset I) : (∑ i ∈ t, ((R i).card:ℝ)*g i) ≤ K * ∑ i ∈ t, g i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk i) (hg _)
  have hl := (ha s).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hg _)) hk')
  have hu : (∑ i ∈ s, ∑ j ∈ R i, g j) ≤ K * ∑ i ∈ b, g i := by
    have hswap : (∑ i ∈ s, ∑ j ∈ R i, g j) =
        ∑ j ∈ b, ∑ _i ∈ R j ∩ s, g j := by
      refine sum_comm' (f := fun _i j => g j) ?_
      intro i j
      rw [mem_inter,←hr i j]
      exact ⟨fun h => ⟨⟨h.2,h.1⟩,hb i h.1 h.2⟩,fun h => ⟨h.1.2,h.1.1⟩⟩
    rw [hswap]
    refine le_trans ?_ (ha b)
    refine sum_le_sum fun j _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_left) (hg _)
  linarith only [hu,hl]

variable {f : I → X → ℂ} {d : ℝ}

theorem W_graph (h : RowBound f d) (hd : 0 < d) (φ : Wave X)
    (hr : ∀ i j, j ∈ R i ↔ i ∈ R j) (hk : ∀ i, ((R i).card:ℝ) ≤ K)
    (hs : s ⊆ b) (hb : ∀ i ∈ s, R i ⊆ b) (hk' : 0 ≤ K) :
    (∑ i ∈ s, ∑ j, W f d φ i j) ≤
      outside R (W f d φ) + 2*K * ∑ i ∈ b, diag f d φ i := by
  have he (i : I) : (∑ j, W f d φ i j) =
      (∑ j ∈ univ \ R i, W f d φ i j) + ∑ j ∈ R i, W f d φ i j :=
    (sum_sdiff (subset_univ _)).symm
  simp_rw [he]
  rw [sum_add_distrib]
  refine add_le_add (row_restrict (fun _ => sum_nonneg fun _ _ => W_nonneg f hd φ _ _) _)
    (le_trans ?_ (graph_cost hr hk hs hb (diag_pos f hd φ) hk'))
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => near_diag h hd φ i j

theorem E_right (h : RowBound f d) (hd : 0 < d) (φ : Wave X)
    (s : Finset I) (P : I → Finset I) :
    (∑ i ∈ s, ∑ j ∈ P i, W f d φ i j) ≤
      (∑ i ∈ s, ∑ j ∈ P i, E f d φ i j) + 2*d*‖denominator f d φ‖^2 := by
  refine (difference s P _ _).trans (add_le_add le_rfl ?_)
  simp_rw [abs_sub_comm (W f d φ _ _)]
  exact E_abs h hd φ

theorem diag_bound (h : RowBound f d) (hd : 0 < d) (φ : Wave X) (b : Finset I) :
    (∑ i ∈ b, diag f d φ i) ≤ self b (E f d φ) + 4*d*‖denominator f d φ‖^2 := by
  have hs := E_right h hd φ b (fun i => {i})
  simp only [sum_singleton] at hs
  have ha := (row_restrict (H_nonneg f hd φ) b).trans (H_total h hd φ)
  simp only [diag,self,sum_add_distrib,←mul_sum]
  linarith only [hs,mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*d by positivity)]

theorem recover_W (h : RowBound f d) (hd : 0 < d) (φ : Wave X) (s : Finset I) :
    ∑ i ∈ s, ‖lower (f i) (denominator f d φ)‖^2 ≤
      2*(∑ i ∈ s, ∑ j, W f d φ i j) + 8*d*‖denominator f d φ‖^2 := by
  have hs := sum_le_sum (s := s) fun i _ => recover f d φ i
  rw [sum_add_distrib,←mul_sum] at hs
  have ha := (row_restrict (debit_nonneg f d φ) s).trans (debit_bound h hd φ)
  have he := (difference s (fun _ => univ) (E f d φ) (W f d φ)).trans
    (add_le_add le_rfl (E_abs h hd φ))
  linarith only [hs,ha,he]

/-- A substitute for (175)–(179). R lists the close angles (including
opposites). Every window of s and its neighbors lies in b. No orthogonality of
the windows is required. -/
theorem capture (h : RowBound f d) (hd : 0 < d) (ψ : Wave X)
    (hr : ∀ i j, j ∈ R i ↔ i ∈ R j) (hk : ∀ i, ((R i).card:ℝ) ≤ K)
    (hs : s ⊆ b) (hb : ∀ i ∈ s, R i ⊆ b) (hk' : 0 ≤ K) :
    let m := fun i j => (⟪test f hd i j ψ,two f ψ i j⟫_ℂ).re
    ∑ i ∈ s, ‖lower (f i) ψ‖^2 ≤ 2*outside R m + 4*K*self b m + (12+16*K)*d*‖ψ‖^2 := by
  have aux (φ : Wave X) :
      ∑ i ∈ s, ‖lower (f i) (denominator f d φ)‖^2 ≤
      2*outside R (E f d φ) + 4*K*self b (E f d φ) + (12+16*K)*d*‖denominator f d φ‖^2 := by
    have ht : outside R (W f d φ) ≤ outside R (E f d φ) + 2*d*‖denominator f d φ‖^2 :=
      E_right h hd φ univ (fun i => univ \ R i)
    linarith only [recover_W h hd φ s,W_graph h hd φ hr hk hs hb hk',ht,
      mul_le_mul_of_nonneg_left (diag_bound h hd φ b) hk']
  simpa only [outside,self,E,test_apply,solution] using aux (resolve f hd ψ)

end LocalTest
end Moat
