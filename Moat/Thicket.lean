module

public import Moat.CanopyAxis
public import Moat.LadderExchange

/-! # Fit a dyadic family of near arcs to the exact remote boundary
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Thicket
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {o e : Bool} {α₀ β ρ ξ Λ₀ : ℝ} {W : Finset (Site L)}

structure Grid (d α : ℝ) (n : ℕ) : Prop where
  pos : 0 < d
  endEq : Fan.width d n = α
  small : α ≤ 1/32

theorem grid (hd : 0 < d) (hα : 8*d ≤ α) (hα' : α ≤ 1/32)
    (hj : α ≤ 4^j*(8*d)) : ∃ n ≤ j, ∃ θ, d ≤ θ ∧ θ ≤ 4*d ∧ Grid θ α n := by
  obtain ⟨n,hn,b,hb,hb',h⟩ := Spoke.choose (by positivity) hα hj
  refine ⟨n,hn,b/8,by linarith,by linarith,by linarith,?_,hα'⟩
  rw [Fan.width,show 8*(b/8)=b by ring,h]

theorem Grid.first (p : Grid d α n) : 8*d ≤ α :=
  (width_base p.pos _).trans_eq p.endEq

theorem Grid.last (p : Grid d α n) (i : Fin n) : Fan.width d i ≤ α := by
  rw [←p.endEq,Fan.width,Fan.width]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.isLt.le)
    (by linarith only [p.pos])

omit [NeZero L] in
theorem Grid.total (p : Grid d α n) (k : Site L) :
    ∑ i : Fin n, Fan.band (Fan.width d i) k = near α k-near (8*d) k := by
  have h (i : ℕ) : Fan.band (Fan.width d i) k =
      near (Fan.width d (i+1)) k-near (Fan.width d i) k := by
    rw [Fan.band,Fan.width,Fan.width,pow_succ',mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => near (Fan.width d (i+1)) k-near (Fan.width d i) k),
    sum_range_sub (fun i => near (Fan.width d i) k),p.endEq,show Fan.width d 0=8*d by simp [Fan.width]]

def cutoff (d α : ℝ) (e : Bool) := if e then α/8 else d

omit [NeZero L] in
theorem overlap (hd : 0 < d) (m : ℕ) (b : ℝ) (l : Site L) :
    #{i : Fin m | mate b (Fan.width d i) l ≠ 0} ≤ 3 := by
  have h {i n : Fin m} (hi : mate b (Fan.width d i) l ≠ 0)
      (hn : mate b (Fan.width d n) l ≠ 0) : ¬ i.val+3 ≤ n.val := by
    intro hin
    linarith only [Fan.separate hd hin,(mate_active hi).2,(mate_active hn).1]
  rw [←card_range 3]
  refine card_le_card_of_injOn (fun i : Fin m => i.val%3)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_
  intro i hi n hn he
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hn).2
  have hi' := h h₁ h₂
  have hn' := h h₂ h₁
  change i.val%3 = n.val%3 at he
  exact Fin.ext (by omega)

theorem square (hd : 0 < d) (r w b : ℝ) (n : ℕ) (k : Site L) :
    ∑ i : Fin n, (peer b (Fan.width d i) (selected r w (Fan.width d i)) k)^2 ≤ 3 := by
  let S := univ.filter (fun i : Fin n => mate b (Fan.width d i) k ≠ 0)
  rw [←sum_subset (subset_univ S) (by
    intro i _ hi
    have hz : mate b (Fan.width d i) k = 0 := by simpa [S] using hi
    simp [peer,cut,hz])]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_).trans ?_
  · have he := UnitMask.cut (mate_unit (L:=L) b (Fan.width d i))
      (S:=shell L (selected r w (Fan.width d i))) k
    exact (pow_le_pow_left₀ he.1 he.2 2).trans_eq (one_pow _)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast overlap hd n b k

end Thicket
end Moat
