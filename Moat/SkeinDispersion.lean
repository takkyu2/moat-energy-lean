module

public import Moat.SkeinPath

/-! # A physical kinetic multiplier in either channel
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

def dispersive (ρ : Index L → Site L) (A : Symbol L I) :=
  tint (fun w => (g (momentum (ρ w)):ℂ)) A

theorem Regular.dispersive (h : Regular d B n A) (hd : 0 < d) (hl : step L ≤ d)
    {ρ : Index L → Site L} (hp : Path ρ) :
    Regular d (34*(4^n*B)) n (Skein.dispersive ρ A) := by
  let f := fun w => phase (ρ w) (ex L)
  let l := fun w => phase (ρ w) (ey L)
  have h₁ := regular_axis h (f:=f) (path_step hd hl hp (Or.inl rfl))
  have h₂ := regular_axis h (f:=l) (path_step hd hl hp (Or.inr rfl))
  have ha := (h₁.add h₂).scale (c:=1/2) (by norm_num)
  have hb := ha.add (h.scale (c:=-1) (by simp))
  have he : Skein.dispersive ρ A =
      fun w i => (1/2:ℂ)*((f w+conj (f w))*A w i+(l w+conj (l w))*A w i)+
        -1*A w i := by
    funext w i
    simp only [Skein.dispersive,Skein.tint,←phase_symbol,f,l]
    ring
  rw [he]
  have hu := le_mul_of_one_le_left h.nonneg (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 4))
  exact hb.mono (by linarith only [hu])

theorem dispersive_build (ρ : Index L → Site L) (A : Symbol L I) (U : Input L I E)
    (w : Index L) :
    build (dispersive ρ A) U w = (g (momentum (ρ w)):ℂ) • build A U w := by
  simp only [build,dispersive,tint,smul_sum,smul_smul]

end Skein
end Moat
