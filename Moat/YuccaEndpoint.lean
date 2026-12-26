module

public import Moat.SeaweedMeasured
public import Moat.HyssopDisk
public import Moat.VaneBack

/-! # Taking the unweighted endpoint cost directly from a raw norm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Chords Moat.Shear Moat.Pane Moat.Axial Moat.Flux Moat.Quill
variable {L : ℕ} [NeZero L] {X : Type} [Fintype X] {Z : Finset (Site L)}
    {n C r : ℝ} {z : Size} {φ : Momentum → ℝ}
    {T : Skein.Input L (Bool × Axial.Label L) (Wave X)}
local notation "𝑉" => volume L
local notation "𝒳" => (Cloud.part L z.u)
local notation "𝑩" => (z.w/(32*C))
local notation "𝒲" => (8*(C*z.w))
local notation "𝔇" => (Tansy.added 𝒳 Z 8 z.w 𝑩 z.α φ T)
local notation "𝒈" => (Hyssop.gate z C φ)
local notation "𝒓" => (Tansy.view 𝒳 Z 8 T)
local notation "𝖒" => ((2*n:ℝ):ℂ)
local notation "𝓣" => (fun ζ => ∑ j, ‖modes T ζ j‖^2)
set_option maxHeartbeats 1100000

omit [Fintype X] in
theorem sample (s : Mesh L z) (hz : Frame r Z) (o : Bool) (ζ : Site L) :
    ‖𝒓 o ζ‖^2 ≤ 𝓣 ζ := by
  have h : ∑ j, (Tray.run 𝒳 (Tansy.vector Z o) 8 ζ j)^2 ≤ 1 :=
    Vane.run_sq s.ready s.small fun l _ => (Tansy.squared hz o l).le
  rw [Tansy.view]
  exact (Lagoon.dual _ _).trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h)

omit [Fintype X] in
theorem disk_point (s : Mesh L z) (hz : Frame r Z) (hd : Offset.Tame C φ)
    (n : ℝ) (P q : Site L) :
    (4*n)^2 * ‖𝔇 P q‖^2 ≤ (64*C^2*n^2)*𝓣 (P+q) := by
  rw [←Coral.mul_norm_sq,Hyssop.expand]
  have hu : ∑ o, (𝒈 P q o)^2 ≤ 2*(2*C)^2 := by
    refine (sum_le_sum (s:=univ) (fun o _ =>
      sq_le_sq.mpr ((Hyssop.bound s hd P q o).trans (le_abs_self (2*C))))).trans_eq ?_
    simp
  have hv : ∑ o, ‖((2*n:ℝ):ℂ) • 𝒓 o (P+q)‖^2 ≤ 2*((2*n)^2*𝓣 (P+q)) := by
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    refine (sum_le_sum (s:=univ) (fun o _ =>
      mul_le_mul_of_nonneg_left (sample (T:=T) s hz o (P+q)) (mul_nonneg (sq_nonneg 2) (sq_nonneg n)))).trans_eq ?_
    simp
  refine (Lagoon.dual _ _).trans ((mul_le_mul hu hv
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  ring

def endpoint (C : ℝ) := 288*C^2*(64*C^2)/2

omit [Fintype X] in
theorem disk (s : Mesh L z) (hz : Frame r Z) (hd : Offset.Tame C φ)
    (hn : 0 < n) (hb : z.σ < 𝑩) (hw : 𝒲 ≤ 1/2) (ht : Skein.raw T ≤ 𝑉/n) :
    PairLog.contact 1 𝔇 ≤ (288*C^2*(64*C^2))*(z.w*(z.w/n*𝑉)) := by
  have hc := zero_lt_one.trans_le hd.one
  have hl : 1 ≤ 𝒲*L := s.fine.trans (mul_le_mul_of_nonneg_right (by
    linarith only [s.width,le_mul_of_one_le_left s.width.le hd.one]) (by positivity))
  refine Hyssop.disk (f:=fun ζ => (64*C^2*n^2)*𝓣 ζ) s.width hn hc hw hl (by positivity)
    (fun _ _ h => (Tansy.live s hd hb hw h).1) (disk_point s hz hd n) ?_
  rw [←mul_sum,Holly.mass]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 64*C^2*n^2)).trans_eq
    (by field_simp)

end Yucca
end Moat
