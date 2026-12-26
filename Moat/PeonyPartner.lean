module

public import Moat.PeonyPatch

/-! # Uniform separation from the radial and angular cuts at both ends of a sampled recoil
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Peony




open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q : Momentum} {a b c r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k : Site L} {C t₀ δ τ p : ℝ}
local notation "𝑺" => Duet.tip L

open Moat.Offset
local notation "𝑶" => Loam.cut p w
local notation "𝒖" => other P j
local notation "𝑯" => Scale x L (p^6) (1/p) w

local notation "𝑸" => arc e (Prod.fst u)
local notation "𝒁" => 2*Offset.value w P*Offset.value w (other P j)
local notation "𝑨" => Cove.denom w j P
local notation "𝒚" => (D,u)


local notation "𝑫" => Offset.endpoint w d
local notation "𝑭" => Far (p^6) (1/p) w
local notation "𝒅" => d D
local notation "𝒎" => Offset.mix (Z 𝑸 (Prod.snd u)) (Z 𝑸 (moved D 𝑸 (Prod.snd u)))

variable {β : Transfer.Point → ℝ}
local notation "𝑩" => β (Dill.point w j P)
local notation "𝑬" => β (Transfer.atArc e (D,u))
local notation "𝒁₀" => (mix (Offset.value w P) (Offset.value w (other P j)))
local notation "𝑪" => (cost (momentum P))
local notation "𝒞" => (cost 𝑸)
local notation "𝒜" => (a₀ D 𝑸 (Prod.snd u))
local notation "𝑹" => (J 𝑸 / J (Ribbon.point e w u))
set_option maxHeartbeats 800000

theorem reflect (h : 𝑯) (hj : closeToTip x w j) (P : Site L) :
    |radialIndex w (other P j) - moved (location w j) (land P) (radialIndex w P)| ≤ x^36 := by
  have hw := h.width
  have hx := h.pos
  have he := g_mixed (land P) 0 (land j)
  rw [add_zero,norm_zero,add_zero] at he
  have hh : Mid.linear (land P) (land j) = w*LZ.shift (location w j) (land P) := by
    rw [Offset.scaled hw j]
    simp only [Mid.linear,LZ.shift,grad,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [hh] at he
  rw [radialIndex,other_band,moved,radialIndex,←(actual_rep P).band,←sub_sub,←sub_div,
    show LZ.shift (location w j) (land P) = w * LZ.shift (location w j) (land P) / w
      from (mul_div_cancel_left₀ _ hw.ne').symm,←sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  refine he.trans ?_
  have hn := Offset.near h hj
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
    hn (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.low (pow_nonneg hx.le 36))
  rw [mul_assoc,←pow_add,←pow_add]
  exact h.drop

theorem remote (hb : Dill.Tame C β) (hj : 𝑩 ≠ 0) :
    ∀ o, 1/C ≤ jac o P := by
  have hh := (hb.apart hj).2.1
  rw [(actual_rep _).1.2,(actual_rep _).2.2] at hh
  rintro (_|_)
  · exact hh.2
  exact hh.1

theorem retained (h : 𝑯) (hb : Dill.Tame C β) (hc : 4*C ≤ 1/p) (hp : p^6 ≤ 1/(2*C))
    (hj : 𝑩 ≠ 0) : 𝑶 P ∧ 𝑶 (other P j) ∧ closeToTip x w j := by
  have hC := hb.pos
  have hx := h.pos
  have hw := h.width
  have hc' := hc.trans h.bound
  have hl : closeToTip x w j := end_local h
    ((Dill.tame_slice hb (land P) (radialIndex w P)).mono
      (by linarith only [hc',hC])) hj
  have he := (hb.apart hj).2.2
  have hi := (hb.size hj).2.2
  have hu := hb.symm (Dill.point w j P)
  have hh : β (Transfer.flip (Dill.point w j P)) ≠ 0 := hu.symm ▸ hj
  have hv : |moved (location w j) (land P) (radialIndex w P)| ≤ C := (hb.size hh).2.2
  have hd := abs_abs_sub_abs_le (radialIndex w (other P j))
    (moved (location w j) (land P) (radialIndex w P))
  have hf := abs_le.mp (hd.trans (reflect h hl P))
  have ht := h.inner
  have hb' : 2*p^6 ≤ 1/C := by field_simp at hp ⊢; linarith only [hp]
  have ha : x^36 ≤ p^6 := by
    have hs : x^36 ≤ x := by simpa using h.mono (i:=1) (j:=36)
    linarith only [ht,hx,hs]
  have ha' := (h.mono (i:=36) (j:=793)).trans ha
  have hm : ∀ v : Site L, height v = |radialIndex w v| * w :=
    fun v => (Offset.height_eq hw v).trans (mul_comm ..)
  refine ⟨⟨⟨fun o => le_trans (by linarith only [hb',h.alpha]) (remote hb hj o),?_⟩,?_⟩,
    ⟨⟨fun o => ?_,?_⟩,?_⟩,hl⟩
  · rw [hm];exact mul_le_mul_of_nonneg_right (hi.trans (by linarith only [hc,hC])) hw.le
  · rw [hm];exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hb',h.alpha]) he.1) hw.le
  · have hj' := abs_le.mp ((jac_move P j o).trans ((Offset.near h hl).trans ha'))
    linarith only [remote hb hj o,hj',hb']
  · rw [hm];exact mul_le_mul_of_nonneg_right (by linarith only [hv,hf,h.cap 36,hb.one,hc]) hw.le
  · rw [hm];exact mul_le_mul_of_nonneg_right (by linarith only [he.2,hf,ha,hb']) hw.le

end Peony
end Moat
