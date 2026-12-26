module

public import Moat.SeamKernel

/-! # Recovering the aligned pairs from a wide low-energy window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l P Q : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}


theorem occurs (hd : 0 < d) (hk : innerCut L d t k ≠ 0) : Thin t k ∧ |s k.2| ≤ 2*d := by
  by_cases he : k ∈ shell L t
  · refine ⟨mem_shell.mp he,?_⟩
    by_contra! hf
    simp [innerCut,cut,he,near,shade_off hd hf.le] at hk
  simp [innerCut,cut,he] at hk

theorem split (hd : 0 < d) (hd' : d ≤ 1/1000000000000) (hh : h ≤ d^2)
    (hy : Admissible r Y) (hr : 16*d ≤ r) (hr' : r ≤ 100*d) (ψ : Wave (Site L)) (T : Tag L) :
    Screen.untouched ψ T Y r (innerCut L d h) = measurement ψ (pass (filterπ L d) T) d h := by
  rw [Screen.residue_eq hy,measurement,Record.P,bill,bill]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [atom_pass,rank]
  by_cases hk : innerCut L d h k = 0
  · simp [hk]
  by_cases hl : innerCut L d h l = 0
  · simp [hl]
  obtain ⟨ha,hb⟩ := occurs hd hk
  obtain ⟨hc,he⟩ := occurs hd hl
  rw [Screen.χ]
  rcases alternatives hd hd' hh ha hb hc he with h₁|h₁
  · rw [(values hd (by linarith) _).1 h₁.1,hy.values.2.2 _ (by linarith only [hr',hd',h₁.2])]
    ring
  rw [(values hd (by linarith) _).2 (by
    linarith only [h₁.1,pow_le_pow_left₀ hd.le hd' 2]),
    hy.values.2.1 _ (by linarith only [h₁.2,hd,hr])]
  ring

def strong (ψ : Wave (Site L)) (T : Tag L) (d : ℝ) :=
  ∀ k l, Spectral.atom ψ T k l ≠ 0 → Seam.width (k+l).1 ≤ 100*d^2

theorem tagged (hd : 0 < d) (hd' : d ≤ 1/1000) (ψ : Wave (Site L)) (T : Tag L) (a : ℝ) :
    strong ψ (Screen.divided a (pass (filterπ L d) T)) d := by
  intro k l hk
  by_contra! hn
  rw [atom_divided,atom_pass,(values hd hd' _).2 hn,zero_mul,mul_zero] at hk
  contradiction

theorem expanded (hd : 0 < d) (ht : strong ψ T d) :
    measurement ψ T (64*d) (d^2) =
      Record.P ψ T (Record.radial L (d^2)) (Record.radial L (d^2)) := by
  simp only [measurement,Record.P,bill,rank,innerCut,Record.radial,cut]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases he : Spectral.atom ψ T k l = 0
  · simp [he]
  by_cases hk : k ∈ shell L (d^2)
  · by_cases hl : l ∈ shell L (d^2)
    · have hu := ht k l he
      have hv : Seam.width (l+k).1 ≤ 100*d^2 := by rwa [add_comm]
      have ha := localize_tip hu (mem_shell.mp hk) (mem_shell.mp hl) hd (sq_pos_of_pos hd)
      have hb := localize_tip hv (mem_shell.mp hl) (mem_shell.mp hk) hd (sq_pos_of_pos hd)
      rw [sqrt_sq hd.le] at ha hb
      simp only [hk,hl,ite_true,near_one (by positivity : 0 < 64*d)
        (by linarith only [ha] : |s k.2| ≤ 64*d),near_one (by positivity : 0 < 64*d)
        (by linarith only [hb] : |s l.2| ≤ 64*d)]
    simp [hl]
  simp [hk]

end Seam
end Moat
