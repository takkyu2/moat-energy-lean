module

public import Moat.AcrossEnvelope
public import Moat.SideRadial

/-! # The scalar transverse pair with the same phase-volume budget as the sine panels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


open Moat.Dual Moat.Spectral Moat.Localized
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b h : ℝ} {M : Family L Unit Unit}


def mask (L : ℕ) (d : ℝ) : VectorMask L Unit Unit := fun _ _ => cross d

def smearData (L : ℕ) [NeZero L] (d : ℝ) : VectorMask L Unit Unit :=
  fun _ _ k l => lift d (k+l)

omit [NeZero L] in
theorem limit_uniform (d t r : ℝ) (k : Site L) :
    limit d t r k ≤ 100000000000*cap d r := min_le_left ..

theorem shift_bound (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hz : Padded r Z)
    (W : VectorMask L Unit Unit)
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t, (∑ i, ∑ j, |W i j l q|) ≤ limit d t r l) :
    Charged (bundle ψ M (smear Z W)) ψ (shell L t) (fee L N d t (cap d r) 1) := by
  intro S T hs ht'
  obtain ⟨hz,Y,hy⟩ := hz
  have hv := volume_pos L
  have hh : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ shell L (3*t) := fun k hk =>
    pushed (Z:=Z) (fun w h => ⟨(hz.2.1 w h).1.trans hrt,(hz.2.1 w h).2.trans hrt⟩) k (hs hk)
  have hu := weighted_smear (T:=T) (by positivity) hψ.unit hm hy W hh
    (fun l hl q hq => (hw l hl q (ht' hq)).trans (limit_uniform d t r l))
    (fun q hq => (sum_le_sum (fun l hl => pow_le_pow_left₀
      (by positivity) (hw l hl q (ht' hq)) 2)).trans (limit_sum hd hd' ht hL hr.le))
  have ha := cap_nonneg d hr.le
  have hc := fee_nonneg L N hd t ha zero_le_one
  have hf := factor_pos hd t
  have ho := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  refine hu.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (comm_cost ht hL ht' d r) (normal_cost hψ hd ht hr hz T)).trans ?_) ho)
  rw [fee,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10000000000000000*√t*(cap d r * √(volume L)))*
    (10000000000000000*√t*(1*factor d t*√N/d^2)) by positivity]


theorem motion_avg (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l)
    (hz : 0 < (Z.card:ℝ)) (hm : ∀ z ∈ Z, Tiny (4*r) z) :
    (∑ i, ∑ j, |(smearData L d - smear Z (smearData L d)) i j k l|) ≤
      limit d t r k := by
  refine vector_average hz _ _ _ _ (fun z hh => ?_)
  simp only [smearData,Fintype.sum_unique]
  refine motion hd hd' hr hrt hk hl ?_
  rw [add_right_comm k z l,gap_comm]
  exact (gap_tiny _ (hm z hh)).trans_eq (by ring)

theorem relative (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrt : r ≤ t) (hbr : b ≤ 4*r) (hz : Padded r Z) (hy : Sized b Y) :
    Charged (bundle ψ M
      (smear Z (smearData L d - smear Y (smearData L d)))) ψ (shell L t)
      (fee L N d t (cap d r) 1) :=
  shift_bound hψ hm hd hd' ht hL hr hrt hz _
    (fun _ hl _ hq => motion_avg hd (by linarith) hr.le hrt (mem_shell.mp hl) (mem_shell.mp hq)
      hy.1 (fun w hw => ⟨(hy.2.1 w hw).1.trans hbr,(hy.2.1 w hw).2.trans hbr⟩))

end Across
end Moat
