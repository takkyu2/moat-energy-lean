module

public import Moat.PlateauLive

/-! # Mixed increments and the translated normalized front
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Plateau
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)

open Moat.Pane Moat.Across

theorem steps (h : Frame r Z) (Y : Finset (Site L)) (m : ℕ) (k : Site L) :
    |soften Z (Cloud.base Y) (m+2) (k+ex L)-soften Z (Cloud.base Y) (m+2) k| ≤ 128/(r*L) ∧
    |soften Z (Cloud.base Y) (m+2) (k+ey L)-soften Z (Cloud.base Y) (m+2) k| ≤ 128/(r*L) ∧
    |soften Z (Cloud.base Y) (m+2) (k+ex L+ey L)-soften Z (Cloud.base Y) (m+2) (k+ex L) -
      (soften Z (Cloud.base Y) (m+2) (k+ey L)-soften Z (Cloud.base Y) (m+2) k)| ≤ (128/(r*L))^2 := by
  have he (n : ℕ) (k : Site L) : |soften Z (Cloud.base Y) n k| ≤ 1 := by
    have hx := soften_unit Z (base_unit Y) n k
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have := h.1
  exact ⟨(h.2.2.2.1.diff h.pos zero_le_one (he (m+1)) k).trans_eq (mul_one _),
    (h.2.2.2.2.diff h.pos zero_le_one (he (m+1)) k).trans_eq (mul_one _),
    Jump.twice h.pos (by positivity) h.2.2.2.1 h.2.2.2.2 (he m) k⟩

theorem regular (h : Frame s Z) (hd : 0 < d) (hd' : d ≤ s)
    (Y : Finset (Site L)) (m : ℕ) (i : Site L) :
    Jet.Smooth d 16384 (fun _ => True) (fun k => soften Z (Cloud.base Y) (m+2) (k-i)) := by
  have hs := h.1
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro k _
    have hu := soften_unit Z (base_unit Y) (m+2) (k-i)
    rw [abs_of_nonneg hu.1]
    exact hu.2.trans (by norm_num)
  · intro k q _ _
    have ha := lipschitz (by positivity : 0 ≤ 128/(s*L))
      (fun k => (steps h Y m k).1) (fun k => (steps h Y m k).2.1) (k-i) (q-i)
    refine ha.trans ?_
    rw [show 4*gap (k-i) (q-i)*L*(128/(s*L)) = 512*gap (k-i) (q-i)/s by field_simp; ring]
    have hg : gap (k-i) (q-i) ≤ 2*gap k q := by simpa [sub_eq_add_neg] using gap_shift k q (-i)
    have := gap_nonneg k q
    exact (div_le_div_of_nonneg_right (by linarith only [hg,this] : 512*gap (k-i) (q-i) ≤ 16384*gap k q) hs.le).trans (div_le_div_of_nonneg_left (by positivity) hd hd')
  · intro k _
    simp only [add_sub_right_comm _ (ex L) i,add_sub_right_comm _ (ey L) i]
    refine (steps h Y m (k-i)).2.2.trans ?_
    rw [div_pow,show (128:ℝ)^2 = 16384 by norm_num]
    gcongr

omit [NeZero L] in
theorem scale {F : Site L → ℝ} {u : ℝ} (hf : Jet.Smooth d A (fun _ => True) F)
    (hu : 0 ≤ u) : Jet.Smooth d (u*A) (fun _ => True) (fun k => u*F k) := by
  refine ⟨mul_nonneg hu hf.pos,?_,?_,?_⟩
  · intro k h
    rw [abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left (hf.size k h) hu
  · intro k q h h'
    rw [←mul_sub,abs_mul,abs_of_nonneg hu,mul_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf.lip k q h h') hu
  · intro k h
    rw [←mul_sub,←mul_sub u,←mul_sub,abs_mul,abs_of_nonneg hu,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf.cross k h) hu

end Plateau
end Moat
