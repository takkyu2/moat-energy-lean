module

public import Moat.TrayLocal

/-! # All six coordinate directions and all three two-leg totals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

def kt (x : Index L) := x.1
def kp (x : Index L) := x.2.1
def kq (x : Index L) := x.2.2

theorem paths (L : ℕ) [NeZero L] :
    Path (kt (L:=L)) ∧ Path (kp (L:=L)) ∧ Path (kq (L:=L)) ∧
      Path (fun x : Index L => last x+kp x) ∧ Path (fun x : Index L => kp x+kq x) ∧
      Path (fun x : Index L => kq x+last x) := by
  simp only [Skein.Path,kt,kp,kq,last]
  have h (v : Index L) (hv : Step v) :
      Short v.1 ∧ Short v.2.1 ∧ Short v.2.2 ∧
      Short (v.1-(v.2.1+v.2.2)+v.2.1) ∧ Short (v.2.1+v.2.2) ∧
      Short (v.2.2+(v.1-(v.2.1+v.2.2))) := by
    rcases v with ⟨z,p,q⟩
    change Ax z ∧ (p,q) = 0 ∨ z = 0 ∧ (Ax p ∧ q = 0 ∨ p = 0 ∧ Ax q) at hv
    simp only [show (0 : Site L × Site L) = (0,0) from rfl,Prod.mk.injEq] at hv
    rcases hv with ⟨hz,rfl,rfl⟩|⟨rfl,⟨hp,rfl⟩|⟨rfl,hq⟩⟩ <;> simp [Short, *]
  exact ⟨⟨fun _ _ => rfl,fun v hv => (h v hv).1⟩,
    ⟨fun _ _ => rfl,fun v hv => (h v hv).2.1⟩,⟨fun _ _ => rfl,fun v hv => (h v hv).2.2.1⟩,
    ⟨by intro x w;simp only [Prod.fst_sub,Prod.snd_sub];abel,fun v hv => (h v hv).2.2.2.1⟩,
    ⟨by intro x w;simp only [Prod.snd_sub,Prod.fst_sub];abel,fun v hv => (h v hv).2.2.2.2.1⟩,
    ⟨by intro x w;simp only [Prod.fst_sub,Prod.snd_sub];abel,fun v hv => (h v hv).2.2.2.2.2⟩⟩

theorem At.shorter {m : ℕ} (h : At d P n A x) (hm : m ≤ n) : At d P m A x := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.drop

end Tray
end Moat
