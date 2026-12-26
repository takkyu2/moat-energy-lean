module

public import Moat.Tiles
public import Moat.Duet

/-! # Exact evaluation of a shifted row at centered lattice momenta
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid Atlas Shear
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {L : ℕ} [NeZero L] {P K : Site L}
local notation "𝑽" => Moat.volume L

open Chords

def Represents (P : Site L) (q : Momentum) :=
  (cos q.1 = Chords.c P.1 ∧ sin q.1 = Chords.s P.1) ∧
    (cos q.2 = Chords.c P.2 ∧ sin q.2 = Chords.s P.2)

theorem actual_rep (K : Site L) : Represents K (land K) :=
  ⟨actual_trig _,actual_trig _⟩

theorem trig_sub {i j : ZMod L} (ha : cos a = Chords.c i ∧ sin a = Chords.s i)
    (hb : cos b = Chords.c j ∧ sin b = Chords.s j) :
    cos (a-b) = Chords.c (i-j) ∧ sin (a-b) = Chords.s (i-j) := by
  have hh := trig_sum (i-j) j
  rw [sub_add_cancel] at hh
  rw [cos_sub,sin_sub,ha.1,ha.2,hb.1,hb.2,hh.1,hh.2]
  constructor
  · linear_combination Chords.c (i-j) * cs j
  · linear_combination Chords.s (i-j) * cs j

theorem Represents.sub (h : Represents P p) (h' : Represents K k) : Represents (P-K) (p-k) :=
  ⟨trig_sub h.1 h'.1,trig_sub h.2 h'.2⟩

omit [NeZero L] in
theorem Represents.band (h : Represents P p) : g p = Duet.band P := by
  rw [g,h.1.1,h.2.1]
  rfl

omit [NeZero L] in
theorem Represents.mass (h : Represents P p) : cost p = cost (momentum P) := by
  rw [cost,J,h.2.2]
  rfl

theorem tip (hL : 4 ∣ L) : Represents (Duet.tip L) Q := by
  have hb := NeZero.pos L
  have hd := Nat.mul_div_cancel' hL
  have hx : angle ((L/4 : ℕ) : ZMod L) = π/2 := by
    rw [angle,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have he : (4:ℝ)*(L/4 : ℕ) = L := by exact_mod_cast hd
    have hp : 0 < (L:ℝ) := by exact_mod_cast hb
    field_simp
    linarith only [he]
  simp [Represents,Chords.c,Chords.s,Duet.tip,Q,hx,show angle (0:ZMod L) = 0 by simp [angle]]

theorem eval_pair (h : Represents P p) (K : Site L) :
    h₂ p (land K) = (Duet.band K)^2 + (Duet.band (P-K))^2 := by
  rw [h₂,(actual_rep K).band,(h.sub (actual_rep K)).band]

end Tiles
end Moat
