module

public import Moat.OppositeSupport
public import Moat.SideCharge

/-! # Clipping both legs before estimating a momentum shift
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Localized Moat.Spectral Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {S T Z Y : Finset (Site L)} {M : Family L Unit Unit}
    {a b A : ℝ} {w z : Site L}


def Focus (ψ : Wave (Site L)) (M : Family L Unit Unit) (r : ℝ) :=
  ∀ k l, Spectral.atom ψ (fun x => M x () ()) k l ≠ 0 → Seen r (k+l)

abbrev Data (L : ℕ) := VectorMask L Unit Unit

def source (L : ℕ) (d : ℝ) : Data L := fun _ _ k l => near d k * near d l
def target (L : ℕ) (d r : ℝ) : Data L := fun _ _ k l => lift d r (k+l)

def clipped (d r t : ℝ) (W : Data L) : Data L :=
  fun i j k l => if live d r t k l then W i j k l else 0

def localized (T : Finset (Site L)) (d r t : ℝ) :=
  T.filter fun q => |s q.2| ≤ reach d r t

def Local (d r t : ℝ) (Z : Finset (Site L)) (W : Data L) :=
  ∀ k l, Seen r (k+l) → Thin t k → Thin t l →
    ∀ w ∈ Z, W () () (k+w) l ≠ 0 → live d r t (k+w) l

variable {W : Data L}

omit [NeZero L] in
theorem Local.value (hh : Local d r t Z W)
    (hx : Seen r (k+l)) (hk : Thin t k) (hl : Thin t l) :
    smear Z W () () k l = smear Z (clipped d r t W) () () k l ∧
    (smear Z W () () k l ≠ 0 → |s l.2| ≤ reach d r t) := by
  simp only [smear_value,clipped]
  constructor
  · congr 1
    refine sum_congr rfl fun w hw => ?_
    by_cases he : W () () (k+w) l = 0
    · simp [he]
    rw [ite_eq_left (hh k l hx hk hl w hw he)]
  intro hn
  obtain ⟨w,hw,he⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hn).1
  exact (hh k l hx hk hl w hw he).2.2

theorem Local.restrict (hh : Local d r t Z W) (hf : Focus ψ M r)
    (hs : S ⊆ shell L t) (ht : T ⊆ shell L t) :
    rect (bundle ψ M (smear Z W)) S T =
      rect (bundle ψ M (smear Z (clipped d r t W))) S (localized T d r t) := by
  simp only [rect,bundle,Fintype.sum_unique]
  refine sum_congr rfl fun k hk => ?_
  rw [localized,sum_filter]
  refine sum_congr rfl fun l hl => ?_
  by_cases hm : Spectral.atom ψ (fun x => M x () ()) k l = 0
  · simp [hm]
  have he := hh.value (hf k l hm) (mem_shell.mp (hs hk)) (mem_shell.mp (ht hl))
  split
  · rw [he.1]
  rename_i hn
  rw [not_ne_iff.mp (fun h => hn (he.2 h)),zero_mul]

theorem local_error (hd : radii d r) (hz : Slant d a Z)
    (ha : a ≤ d*r) (ha' : a ≤ t) :
    Local d r t Z (source L d - target L d r) := by
  intro k l hp hk hl w hw he
  simp only [Pi.sub_apply,source,target] at he
  by_cases hn : near d (k+w)*near d l = 0
  · rw [hn,zero_sub,neg_ne_zero,add_right_comm] at he
    have hf := hp.active hd (hz.2.1 w hw) ha (no_move d) (mul_pos hd.1 hd.2.2.1).le
    rw [add_zero] at hf
    exact live_of_narrow hp hd (hz.2.1 w hw) ha ha' hk hl (hf he)
  exact live_of_product hp hd (hz.2.1 w hw) ha ha' hk hn

theorem local_diff (hd : radii d r) (hz : Slant d a Z) (hy : Slant d b Y)
    (ha : a ≤ d*r) (ha' : a ≤ t) (hb : b ≤ d*r) :
    Local d r t Z (target L d r - smear Y (target L d r)) := by
  intro k l hp hk hl w hw he
  simp only [Pi.sub_apply,target,smear_value,add_right_comm k w l] at he
  refine live_of_narrow hp hd (hz.2.1 w hw) ha ha' hk hl ?_
  by_contra hn
  have hh (z : Site L) (hm : Move d b z) :
      lift d r (k+l+w+z) = 0 :=
    not_ne_iff.mp fun h => hn (hp.active hd (hz.2.1 w hw) ha hm hb h)
  have hu : lift d r (k+l+w) = 0 := by
    have h := hp.active hd (hz.2.1 w hw) ha (no_move d) (mul_pos hd.1 hd.2.2.1).le
    rw [add_zero] at h
    exact not_ne_iff.mp fun hx => hn (h hx)
  apply he
  rw [hu,sum_eq_zero,zero_div,sub_zero]
  exact fun z he => by rw [add_right_comm (k+w) z l,add_right_comm k w l,hh z (hy.2.1 z he)]

end Opposite
end Moat
