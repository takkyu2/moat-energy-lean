module

public import Moat.VerbenaTint
public import Moat.SkeinDispersion

/-! # Dispersion on the physical leg in four-frequency variables
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {A C : Symbol L I} {D : ℝ}


open Moat.Atlas
open Moat.Skein (Short Ax short_phase)

def last (w : Index L) := w.1-(w.2.1+w.2.2.1+w.2.2.2)
def Path (ρ : Index L → Site L) :=
  (∀ w v, ρ (w-v) = ρ w - ρ v) ∧ ∀ v, Step v → Short (ρ v)

theorem last_path (L : ℕ) [NeZero L] : Path (last (L:=L)) := by
  constructor
  · intro w v
    simp only [last,Prod.fst_sub,Prod.snd_sub]; abel
  rintro ⟨k,p,q,u⟩ h
  simp only [Step,Out,Skein.Step,Skein.Out,show (0 : Skein.Index L) = (0,0,0) from rfl,
    show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at h
  rcases h with ⟨hk,rfl,rfl,rfl⟩|⟨rfl,⟨hp,rfl,rfl⟩|⟨rfl,⟨hq,rfl⟩|⟨rfl,hu⟩⟩⟩ <;>
    simp [last,Short, *]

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

def dispersive (ρ : Index L → Site L) (A : Symbol L I) :=
  tint (fun w => (g (momentum (ρ w)):ℂ)) A

theorem Regular.dispersive (h : Regular d B n A) (hd : 0 < d) (hl : step L ≤ d)
    {ρ : Index L → Site L} (hp : Path ρ) :
    Regular d (34*(4^n*B)) n (Verbena.dispersive ρ A) := by
  let f := fun w => phase (ρ w) (ex L)
  let l := fun w => phase (ρ w) (ey L)
  have h₁ := regular_axis h (f:=f) (path_step hd hl hp (Or.inl rfl))
  have h₂ := regular_axis h (f:=l) (path_step hd hl hp (Or.inr rfl))
  have ha := (h₁.add h₂).scale (c:=1/2) (by norm_num)
  have hb := ha.add (h.scale (c:=-1) (by simp))
  have he : Verbena.dispersive ρ A =
      fun w i => (1/2:ℂ)*((f w+conj (f w))*A w i+(l w+conj (l w))*A w i)+
        -1*A w i := by
    funext w i
    simp only [Verbena.dispersive,Verbena.tint,←phase_symbol,f,l]
    ring
  rw [he]
  have hu := le_mul_of_one_le_left h.nonneg (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4))
  exact hb.mono (by linarith only [hu])

theorem dispersive_build (ρ : Index L → Site L) (A : Symbol L I) (U : Input L I E)
    (w : Index L) :
    build (dispersive ρ A) U w = (g (momentum (ρ w)):ℂ) • build A U w := by
  simp only [build,dispersive,tint,smul_sum,smul_smul]

end Verbena
end Moat
