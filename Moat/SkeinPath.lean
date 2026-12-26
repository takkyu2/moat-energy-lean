module

public import Moat.SkeinTint
public import Moat.Strip
public import Moat.Atlas

/-! # Unit-step character bounds in total momentum coordinates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {A C : Symbol L I} {D : ℝ}

open Moat.Atlas

def first (w : Index L) := w.1-w.2.1
def last (w : Index L) := w.1-(w.2.1+w.2.2)
def Short (v : Site L) := v = 0 ∨ Ax v ∨ Ax (-v)
def Path (ρ : Index L → Site L) :=
  (∀ w v, ρ (w-v) = ρ w - ρ v) ∧ ∀ v, Step v → Short (ρ v)

theorem first_path (L : ℕ) [NeZero L] : Path (first (L:=L)) := by
  constructor
  · intro w v
    simp only [first,Prod.fst_sub,Prod.snd_sub]; abel
  rintro ⟨k,p,q⟩ h
  change Ax k ∧ (p,q) = 0 ∨ k = 0 ∧ (Ax p ∧ q = 0 ∨ p = 0 ∧ Ax q) at h
  simp only [show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
  rcases h with ⟨hk,rfl,rfl⟩|⟨rfl,⟨hp,rfl⟩|⟨rfl,hq⟩⟩ <;> simp [first,Short, *]

theorem last_path (L : ℕ) [NeZero L] : Path (last (L:=L)) := by
  constructor
  · intro w v
    simp only [last,Prod.fst_sub,Prod.snd_sub]; abel
  rintro ⟨k,p,q⟩ h
  change Ax k ∧ (p,q) = 0 ∨ k = 0 ∧ (Ax p ∧ q = 0 ∨ p = 0 ∧ Ax q) at h
  simp only [show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
  rcases h with ⟨hk,rfl,rfl⟩|⟨rfl,⟨hp,rfl⟩|⟨rfl,hq⟩⟩ <;> simp [last,Short, *]

theorem short_phase (hx : Ax x) (hy : Short y) :
    ‖1-phase x y‖ ≤ step L := by
  have hp : 0 ≤ step L := by unfold step;positivity
  have he : ‖1-ZMod.stdAddChar (1:ZMod L)‖ ≤ step L := by
    rw [norm_sub_rev]
    refine (HC.phase_lipschitz _).trans ?_
    rw [angle,←mul_div_assoc,step]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply mul_le_of_le_one_right (by positivity)
    have hi : (1:ZMod L).val ≤ 1 := by
      simpa only [Nat.cast_one,ZMod.val_natCast] using (show ((1:ℕ):ZMod L).val ≤ 1 by
        rw [ZMod.val_natCast]; exact Nat.mod_le ..)
    exact_mod_cast hi
  have hv (v : Site L) (ha : Ax v) : ‖1-phase x v‖ ≤ step L := by
    rcases hx with rfl|rfl <;> rcases ha with rfl|rfl <;>
      simp [phase,ex,ey,AddChar.map_zero_eq_one,he,hp]
  rcases hy with rfl|ha|ha
  · simpa only [phase_comm x 0,zero_phase,sub_self,norm_zero] using hp
  · exact hv y ha
  have hh := hv (-y) ha
  rwa [phase_neg,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj] at hh

theorem path_step (hd : 0 < d) (hl : step L ≤ d) {ρ : Index L → Site L} (h : Path ρ)
    (hx : Ax x) : UnitStep d (fun w => phase (ρ w) x) := by
  refine ⟨fun w => phase_norm ..,fun v hv => ⟨((1/d:ℝ):ℂ)*(1-phase x (-ρ v)),?_,?_⟩⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/d),
      one_div,inv_mul_le_iff₀ hd,mul_one]
    refine (short_phase hx ?_).trans hl
    have hs := h.2 v hv
    simp only [Short,neg_eq_zero,neg_neg] at *
    tauto
  intro w
  dsimp only
  rw [h.1,phase_comm _ x,phase_comm _ x,sub_eq_add_neg (ρ w),phase_add]
  ring

end Skein
end Moat
