module

public import Moat.FacetShapeCost

/-! # Comparison of the two smearings on a broad shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}
variable {m n : ℕ} {G : ℕ → ℝ}
open Moat.Crest

theorem change_one (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hh : 0 < h) (ha : 0 < a) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hat : 2*a ≤ t) (hz : Shape h a Z) (hy : Shape h a Y) :
    Charged (bundle ψ M (smear Z (liftedMask L σ d - smear Y (liftedMask L σ d)))) ψ
       (shell L t) (changeCost L N d h a t) := by
  intro S T hs ht'
  obtain ⟨_,hz'⟩ := hz.cover
  obtain ⟨_,hy'⟩ := hy.cover
  let W := liftedMask L σ d - smear Y (liftedMask L σ d)
  have hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ envelope d t a l q :=
    fun l hl q hq => vector_average hy'.1 _ l q _ fun z h =>
      shift_gap f.hσ f.hd f.hd' ha.le (by linarith) (mem_shell.mp hl) (mem_shell.mp hq) (hy.close z h)
  have hv := volume_pos L
  have hc : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ shell L (3*t) := by
    intro k hk z hx
    apply mem_shell.mpr
    refine (change_g _ k).trans ?_
    linarith only [hz.close z hx k,hat,show height k ≤ t from mem_shell.mp (hs hk)]
  have hd := f.hd
  have hu := weighted_smear (T:=T) (by positivity) hψ.unit hM hz' W hc
    (fun l hl q hq => (hw l hl q (ht' hq)).trans (envelope_max hd f.hd' ha.le t l q))
    (fun q hq => (sum_le_sum (fun l hl => pow_le_pow_left₀
      (by positivity) (hw l hl q (ht' hq)) 2)).trans (envelope_sum hd f.hd' ht hL ha.le q))
  have he := change_pos L N hd hh ha ht
  have hf := gain_good hd t
  have ho := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine hu.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (shape_comm hd ht hL ha ht') (shape_normal hψ hd ht hh ha hz T)).trans ?_) ho)
  rw [changeCost,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10^30*√t*(a/d^2*√𝑉))*
    (10^30*√t*(a/h*gain d t*√N/d^2)) by positivity]

theorem change_both (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (hh : 0 < h) (ha : 0 < a) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hat : 2*a ≤ t) (hz : Shape h a Z) (hy : Shape h a Y) :
    Charged (bundle ψ M (smear Z (liftedMask L σ d) - smear Y (liftedMask L σ d))) ψ
       (shell L t) (2*changeCost L N d h a t) := by
  rw [smear_difference,two_mul]
  exact (change_one f hψ hM hh ha ht hL hat hz hy).subtract
    (change_one f hψ hM hh ha ht hL hat hy hz)

end Facet
end Moat
