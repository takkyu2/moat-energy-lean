module

public import Moat.YuccaEndpoint
public import Moat.YuccaTriple

/-! # Converting the endpoint norm to the unweighted outgoing mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Yucca
open Moat.Chords Moat.Shear Moat.Pane Moat.Axial Moat.Flux Moat.Quill
variable {L : ℕ} [NeZero L] {X : Type} {Z : Finset (Site L)}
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : Site L → Site L → ℝ}
local notation "𝑲" => Site L

theorem outgoing (U : 𝑲 → 𝑲 → E) (hm : ∀ k q, |m k q| ≤ 1) :
    Lotus.mass (Flux.outgoing m U) ≤ 𝑉^2/2*PairLog.contact 1 U := by
  have hv := volume_pos L
  calc
    _ ≤ ∑ k : 𝑲, ∑ q : 𝑲, ∑ v : 𝑲, ‖U (k+q) v‖^2 := by
      simp only [Lotus.mass,Lotus.cost,one_mul]
      refine sum_le_sum fun k _ => sum_le_sum fun q _ => sum_le_sum fun v _ => ?_
      rw [Flux.outgoing,norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hm k q)) 2
    _ = _ := by
      have hh (k : 𝑲) : ∑ q, ∑ v, ‖U (k+q) v‖^2 = ∑ P, ∑ v, ‖U P v‖^2 :=
        Equiv.sum_comp (Equiv.addLeft k) (fun P => ∑ v, ‖U P v‖^2)
      simp only [hh,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,
        PairLog.contact,one_mul]
      rw [sum_comm,←mul_assoc,show 𝑉^2/2*(2/𝑉) = 𝑉 by field_simp]
      rfl

theorem send (s : Mesh L z) (hz : Frame r Z) (hd : Offset.Tame C φ)
    (hn : 0 < n) (hb : z.σ < 𝑩) (hw : 𝒲 ≤ 1/2) (ht : Skein.raw T ≤ 𝑉/n) :
    Lotus.mass (Seaweed.added z Z C φ T) ≤ endpoint C*z.w*(𝑉^2*(z.w/n*𝑉)) := by
  unfold Seaweed.added
  refine (outgoing _ ?_).trans ((mul_le_mul_of_nonneg_left
    (disk s hz hd hn hb hw ht) (by positivity : 0 ≤ 𝑉^2/2)).trans_eq (by unfold endpoint;ring))
  intro k q
  have h := Vane.escape_unit 𝒳 8 z.θ (2*z.σ)
  rw [abs_neg,abs_mul,abs_of_nonneg (h k).1,abs_of_nonneg (h q).1]
  exact (mul_le_of_le_one_right (h k).1 (h q).2).trans (h k).2

end Yucca
end Moat
