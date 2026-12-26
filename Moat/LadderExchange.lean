module

public import Moat.LadderScalar
public import Moat.LadderSync

/-! # The exchanged test family with annulus-dependent radial widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}


def selected (r w τ : ℝ) := min (r*τ) (w*√τ)

def record (Z : Finset (Site L)) (r w d : ℝ) (m : ℕ) (i : Fin m × Site L) : Site L → ℝ :=
  back Z r (peer d (width d i.1) (selected r w (width d i.1))) i.2

theorem away (hd : 0 < d) (h : ℝ) (Z : Finset (Site L)) (r w : ℝ) (m : ℕ)
    (i : Fin m × Site L) (k : Site L) :
    record Z r w d m i k * innerCut L d h k = 0 := by
  rw [record,back,div_mul_eq_mul_div,mul_assoc,peer_away hd,mul_zero,zero_div]

theorem peer_sq (hd : 0 < d) (r w : ℝ) (m : ℕ) (k : Site L) :
    ∑ i : Fin m, (peer d (width d i) (selected r w (width d i)) k)^2 ≤ 3 := by
  let S := univ.filter (fun i : Fin m => mate d (width d i) k ≠ 0)
  rw [←sum_subset (subset_univ S) (by
    intro i _ hi
    have hz : mate d (width d i) k = 0 := by simpa [S] using hi
    simp [peer,cut,hz])]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_).trans ?_
  · have he := UnitMask.cut (mate_unit (L:=L) d (width d i)) (S:=shell L (selected r w (width d i))) k
    exact (pow_le_pow_left₀ he.1 he.2 2).trans_eq (one_pow _)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast Fan.overlap hd m k

theorem record_mass (hψ : State .hard N ψ) (hz : Admissible r Z)
    (hd : 0 < d) (w : ℝ) (m : ℕ) :
    ∑ i, Spectral.mass ψ (record Z r w d m i) ≤ 90000000*N := by
  have he := sum_mass_le ψ (fun i : Fin m => peer d (width d i) (selected r w (width d i)))
    (S:=univ) (fun i k hk => (hk (mem_univ _)).elim) (peer_sq hd r w m)
  rw [Spectral.occ,mode_mass hψ] at he
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s:=(univ : Finset (Fin m))) fun i _ => back_mass hz ψ (peer d (width d i) (selected r w (width d i)))).trans ?_
  rw [←mul_sum]
  linarith only [he,Nat.cast_nonneg (α:=ℝ) N]


def rate (τ t a b : ℝ) := √(1/b^2+10^13*τ*t/a)

theorem rate_pos (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    0 < rate τ t a b := by unfold rate;positivity

theorem take (hz : Admissible r Z) (ha : 0 < a) (ht : 0 < t) (hτ : t ≤ τ)
    (hl : 1 ≤ t*L) (d b : ℝ) :
    takeCost (back Z r (peer d τ t)) a b ≤ rate τ t a b := by
  have hv := volume_pos L
  have hh := ht.trans_le hτ
  apply sqrt_le_sqrt
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ((div_le_iff₀ hv).mpr ?_) ha.le)
  have he := (mate_support (L:=L) d τ).area ht hτ hl
  change area (peer d τ t (L:=L)) ≤ _ at he
  linarith only [back_area hz (peer d τ t),he,show 0 < τ*t*volume L by positivity]

theorem line_eq (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z)
    (Q : I → Site L → ℝ) (ψ : Wave (Site L)) {c : ℝ} (hc : 0 < c) (τ t : ℝ) :
    Fan.pair ψ (Bridge.read Z r d h w b Q p.apos) d τ t =
      c * Localized.line (Screen.bundle c (back Z r (peer d τ t))
          (value Z r d h w b Q p.apos)) ψ
        (innerCut L d w) (front Z (Fan.leg τ t)) := by
  rw [Fan.pair,Bridge.read,swap_exact hz,Localized.line,mul_sum]
  exact sum_congr rfl fun i _ => Screen.P_divided hc ψ _ _ _

theorem subfamily (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z)
    (i : Fin m) (hi : width d i = τ) (ht : t = selected r w τ) (ht' : 0 < t)
    (hτ : t ≤ τ) (hl : 1 ≤ t*L) :
    Free (Screen.bundle (rate τ t a b) (back Z r (peer d τ t))
      (value Z r d h w b (record Z r w d m) p.apos)) := by
  subst τ
  subst t
  exact moves p.beta p.apos p.bounded Z r (Bridge.strip L d h w) (record Z r w d m)
    (Fan.slice i L) (rate_pos (ht'.trans_le hτ) ht' p.apos p.beta)
    (take hz p.apos ht' hτ hl d b)

end Ladder
end Moat
