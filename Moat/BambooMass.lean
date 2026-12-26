module

public import Moat.BambooDiagonal
public import Moat.BambooTraces
public import Moat.SkeinBound

/-! # Price of exceptional centers and the full diagonal for a smooth matrix
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bamboo
open Moat.Cloud Moat.Pane Moat.Chords Moat.Spectral Moat.Aperture
variable {L : ℕ} [NeZero L] {a b d r s : ℝ} {X E I : Type} [Fintype X]
    [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z S : Finset (Site L)} {k x y : Site L}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000

open Moat.Mirror Moat.Aegis
local notation "𝑯" => main I r S
local notation "𝑭" => main I r (∅ : Finset 𝑲)
local notation "𝑿" => Space I 𝑲
local notation "𝒀" => Wave 𝑿

open Moat.Skein
variable {V : Site L → Site L → Site L → Wave (Space I (Site L))}
local notation "𝓥" => (two (render (bulk V)))

variable {J : Type} [Fintype J] {B C t P Q R U M : ℝ}
    {A : Symbol L J} {T : Input L J (Wave (Space I (Site L)))}
local notation "𝓓" => field A T
local notation "𝔊" => render (bulk V)

omit [Fintype X] in
theorem slice (d : ℝ) (V : Skein.Index L → Wave X) (x : 𝑲) :
    Cradle.front (Skein.center d x) (two V x) ≤
      ∑ j, burden d j*Twill.mask d (x-j.1)*‖V j‖^2 := by
  rw [←Skein.translate]
  refine le_trans ?_ (single_le_sum
    (f:=fun y => ∑ i, ∑ l, burden d (y,i-y,l-y)*Twill.mask d (x-y)*‖V (y,i-y,l-y)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Twill.mask_pos ..)) (sq_nonneg _)) (mem_univ x))
  simp only [sub_self,mask_zero,mul_one]
  exact le_rfl

omit [Fintype I] in
theorem price (hd : 0 < d) (hL : 1 ≤ d*L) (hA : Regular d B 8 A)
    (hp : ∀ y, ∑ i, ‖T y i‖^2 ≤ P) (hp₀ : 0 ≤ P) (x : 𝑲) :
    Cradle.front (Skein.center d x) (two 𝓓 x) ≤ 4^6*B*((102*d*L)^2*P) := by
  refine ((slice d 𝓓 x).trans (charge_one hd hA.down.down T x)).trans ?_
  have hb := hA.nonneg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hp y)
    (Twill.mask_pos d (x-y))).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (Twill.centered hd hL x) hp₀

theorem diagonal (hZ : Frame s Z) (hd : 0 < d) (hl : 128/(s*L) ≤ d)
    (hL : 1 ≤ s*L) (hs : S ⊆ shell L s) (V : Skein.Index L → 𝒀) :
    Yarrow.diagonal d 𝑭 V ≤
      (2+3072*s)*firstCost d 𝑯 V + 3072*s*firstCost d 𝑭 V := by
  simp only [Yarrow.diagonal,firstCost,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (site hZ hd hl hL hs j.1 (V j))
    (show 0 ≤ burden d j from mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
  ring

end Bamboo
end Moat
