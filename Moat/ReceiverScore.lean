module

public import Moat.ReceiverFold

/-! # Exact physical three-leg expression for the symmetrized packet score
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}
open Moat.Patchwork
variable {ψ : Wave (Site L)} {N : ℕ}

def line (r : ℝ) (F : Bool → H → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L))
    (u : Bool → K → Site L → ℝ) (w : Bool → H → Site L → ℝ)
    (ψ : Wave (Site L)) :=
  ∑ o, ∑ k, ∑ j, ∑ y, (⟪V y (o,k) (record I r ψ),record I r
    (lower (packet (F o j) y) (lower (packet (w o j) y) (lower (packet (u o k) y) ψ)))⟫_ℂ).re

omit [Nonempty I] in
theorem double_score (r d : ℝ)
    (T : Site L → (Bool × K) × H → Op I (Site L))
    (u : Bool → K → Site L → ℝ) (w : Bool → H → Site L → ℝ)
    (ψ : Wave (Site L)) :
    score r d (flat T) (couple u w) ψ = 2 * ∑ o, ∑ k, ∑ j,
      rect (Spectral.atom ψ (tag r (fun y => T y ((o,k),j))) *
        rank (u o k) (w o j)) (shell L d) (shell L d) := by
  let val (k q : Site L) := ∑ o, ∑ i, ∑ j,
    Spectral.atom ψ (tag r (fun y => T y ((o,i),j))) k q * rank (u o i) (w o j) k q
  have he (k q : Site L) :
      bundle ψ (assemble r (flat T)) (source (couple u w)) k q = val k q + val q k := by
    simp only [bundle,assemble,flat,source,couple,Fintype.sum_unique,Fintype.sum_prod_type,
      val,rank,←sum_add_distrib]
    refine sum_congr rfl fun o _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [atom_comm _ _ q k]
    unfold Mirror.tag
    ring
  rw [score,Spectral.level,rect]
  simp only [he,sum_add_distrib]
  conv => lhs; arg 2; rw [sum_comm]
  rw [←two_mul]
  congr 1
  simp only [val,rect,Pi.mul_apply]
  conv => lhs; arg 2; ext k;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  conv => lhs; arg 2; ext k;rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv => lhs; arg 2; ext k;rw [sum_comm]
  rw [sum_comm]

omit [Nonempty I] in
theorem full_rect (T : Tag L) {f g : Site L → ℝ}
    (hf : ∀ k, d ≤ height k → f k = 0) (hg : ∀ k, d ≤ height k → g k = 0) :
    rect (Spectral.atom ψ T * rank f g) (shell L d) (shell L d) =
      bill (Spectral.atom ψ T) (rank f g) := by
  have hc {v : Site L → ℝ} (hv : ∀ k, d ≤ height k → v k = 0) :
      cut (shell L d) v = v := by
    funext k
    by_cases h : k ∈ shell L d
    · exact ite_eq_left h
    simp [cut,h,hv k (le_of_not_ge (fun hh => h (mem_shell.mpr hh)))]
  conv => rhs; rw [←hc hf,←hc hg,←rect_bill]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => mul_comm ..

theorem physical (hr : 1 < r) (j : I)
    (V : Site L → Bool × K → Op I (Site L)) (F : Bool → H → Site L → ℝ)
    (hu : ∀ o, inside d (u o)) (hw : ∀ o, inside d (w o)) (ψ : Wave (Site L)) :
    score r d (flat (Relay.privateList r j (byAxis K F) V)) (couple u w) ψ =
      2*line r F V u w ψ := by
  rw [double_score,line]
  congr 1
  refine sum_congr rfl fun o _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [full_rect _ (hu o k) (hw o l),Mirror.packet_pair hr j]
  simp only [Relay.privateList,byAxis,LinearMap.comp_apply,raise_adj,private_lower hr]

end Receiver
end Moat
