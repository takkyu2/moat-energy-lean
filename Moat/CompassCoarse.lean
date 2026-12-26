module

public import Moat.CompassMax
public import Moat.Patchwork

/-! # Coarse transverse data before extension and angular recentering
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P : Site L} {o : Bool}
  {u v a b c₀ t x y R α η σ r D e : ℝ}

open Moat.Patchwork
variable {J : Type} [Fintype J] {A C d w : ℝ} {W : Site L → J → ℝ}
    {F : Site L → Site L → J → ℝ} {Z : Finset (Site L)}

/-- A single sheet at tolerance t. The Jacobian bound is measured on its remote leg. -/
def Pair (α η t : ℝ) (o : Bool) (P k l : Site L) :=
  height k ≤ t ∧ height l ≤ t ∧ gap P (k+l) ≤ t ∧
    jac o k ≤ η/4 ∧ |Chords.c (turn o k).1| ≤ η/4 ∧ 2*α ≤ jac o l

def Sheets (α η t A : ℝ) (W : Site L → J → ℝ) :=
  ∀ P, W P ≠ 0 → ∃ o k l, Pair α η t o P k l ∧ ∑ j, W P j^2 ≤ A*π*jac o l

/-- All inequalities concern the scalar mesh and the six supplied widths. -/
structure Grid (L : ℕ) (α η t R σ : ℝ) : Prop where
  angle : 0 < α
  radius : 0 ≤ R
  small : R ≤ 1
  jump : 8*t ≤ α*R
  mesh : 2*step L ≤ R
  tip : 0 < η
  narrow : η ≤ α
  unit : η ≤ 1
  drift : 32*R ≤ η
  residual : 8*R^2+4*step L ≤ η*σ

theorem sheets (h : Data (2*α) (η/4) A C t F) :
    Sheets α η t A (lift (2*α) C F) := by
  intro p hp
  obtain ⟨i,x,y,hx,hy,hp,hk,hc,hl,hq⟩ := (h.position hp).2
  exact ⟨i,x,y,⟨hx,hy,hp,hk,hc,hl⟩,hq⟩

theorem Pair.shift (h : Pair α η t o (P+z) k l) (hz : gap z 0 ≤ w) :
    Pair α η (t+2*w) o P k l := by
  obtain ⟨hk,hl,hp,hi,hc,hj⟩ := h
  have hx := (gap_nonneg ..).trans hz
  have he : gap P (P+z) ≤ 2*w := by
    rw [gap_comm,add_comm]
    simpa only [zero_add] using (gap_shift z 0 P).trans (by linarith : 2*gap z 0 ≤ 2*w)
  exact ⟨by linarith,by linarith,by linarith only [gap_tri P (P+z) (k+l),he,hp],hi,hc,hj⟩

theorem Pair.correct (h : Pair α η t o P k l) (s : Grid L α η t R σ) :
    α ≤ jacobian α η σ P ∧ jac o l ≤ jacobian α η σ P + η := by
  obtain ⟨hk,hl,hp,ha,hc,hj⟩ := h
  obtain ⟨i,j,_,hij,_,_,he⟩ := arc s.angle s.radius s.small s.jump s.mesh s.tip
    s.narrow s.unit s.drift s.residual hk hl hp hc ha hj
  exact ⟨hij.2.2.2.2.2.trans (greatest hij),he.trans (add_le_add (greatest hij) le_rfl)⟩

theorem Pair.relative (h : Pair α η t o P k l) (s : Grid L α η t R σ)
    (he : 0 ≤ e) (hη : η ≤ e*α) :
    jac o l ≤ (1+e)*jacobian α η σ P := by
  have hh := h.correct s
  linarith only [hh.2,hη,mul_le_mul_of_nonneg_left hh.1 he]

end Compass
end Moat
