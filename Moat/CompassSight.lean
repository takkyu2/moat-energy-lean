module

public import Moat.CompassSmooth

/-! # Simultaneous spectator and remote-angle witnesses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Compass

open Moat.Chords Moat.Atlas Moat.Shear Moat.Slant
variable {L : ℕ} [NeZero L] {k l q z P v : Site L} {o : Bool}
  {u a b c₀ t x y R α η σ r D e : ℝ}

open Moat.Patchwork
variable {J : Type} [Fintype J] {A C d w : ℝ} {W : Site L → J → ℝ}
    {F : Site L → Site L → J → ℝ} {Z : Finset (Site L)}

variable {H : Type} [Fintype H] {Q : J → H → Site L → ℝ}
  {M : Site L → J × H → ℝ}

def transverseMin (α : ℝ) (v : Site L) :=
  max α (min (jac false v) (jac true v)/2)

omit [NeZero L] in
theorem transverseMin_pos (hα : 0 < α) (hα' : α ≤ 1) (v : Site L) :
    0 < transverseMin α v ∧ transverseMin α v ≤ 1 := by
  exact ⟨hα.trans_le (le_max_left ..),max_le hα' (by linarith only [min_le_left (jac false v) (jac true v),show jac false v ≤ 1 from s_range _])⟩

omit [NeZero L] in
theorem min_le (o : Bool) (v : Site L) :
    min (jac false v) (jac true v) ≤ jac o v := by
  cases o
  · exact min_le_left ..
  exact min_le_right ..

def Reads (α η t b : ℝ) (M : Site L → J × H → ℝ) (Q : J → H → Site L → ℝ) :=
  ∀ P v j h, M P (j,h) ≠ 0 → Q j h v ≠ 0 →
    ∃ o k l, Pair α η t o P k l ∧ jac o v ≤ jac o l+b

omit [Fintype J] [Fintype H] in
theorem Reads.smooth (h : Reads α η t b M Q)
    (hd : ∀ z ∈ Z, gap z 0 ≤ w) :
    Reads α η (t+2*w) b (Trio.smooth Z M) Q := by
  intro p v j i hp hv
  obtain ⟨z,hz,hj⟩ := smooth_at hp
  obtain ⟨o,k,l,ha,hb⟩ := h _ _ _ _ hj hv
  exact ⟨o,k,l,ha.shift (hd z hz),hb⟩

omit [Fintype J] [Fintype H] in
theorem Reads.active (h : Reads α η t b M Q) (s : Grid L α η t R σ)
    (hb : b+η ≤ α) {i : J} {j : H} (hm : M P (i,j) ≠ 0) (hq : Q i j v ≠ 0) :
    transverseMin α v ≤ jacobian α η σ P := by
  obtain ⟨o,k,l,hp,hl⟩ := h _ _ _ _ hm hq
  have hh := hp.correct s
  exact max_le hh.1 (by linarith only [min_le o v,hh.1,hh.2,hb,hl])

omit [Fintype J] [Fintype H] in
theorem Reads.arc (h : Reads α η t b M Q) (s : Grid L α η t R σ)
    {i : J} {j : H} (hm : M P (i,j) ≠ 0) (hq : Q i j v ≠ 0) :
    ∃ o k l, Arc α η σ o P k l ∧ jac o l = jacobian α η σ P := by
  obtain ⟨o,k,l,hp,_⟩ := h _ _ _ _ hm hq
  exact exists_arc (s.angle.trans_le (hp.correct s).1)

end Compass
end Moat
