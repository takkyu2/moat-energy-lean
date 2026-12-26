module

public import Moat.AtlasLog

/-! # Scattering near one tip with signed lattice representatives
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Scatter
open Moat.Atlas Moat.Weave
variable {B : ℕ} [NeZero B] {p k : Site B} {i j : ZMod B}
    {r K δ C ε U h D x y a b u : ℝ}

def jac (p : Site B) := |sin (node p.2)|

def Low (δ U : ℝ) (p : Site B) := δ ≤ jac p ∧ |Duet.band p| ≤ U

def head (B : ℕ) (i j : ZMod B) := Duet.tip B + (i,j)

def other (p : Site B) (i j : ZMod B) := last (Duet.tip B) p (head B i j)

def base (p : Site B) (i : ZMod B) :=
  cos (node p.1 + node i) + cos (node p.2) - 1

def price (p : Site B) (i j : ZMod B) :=
  toll (Duet.tip B) Weave.dispersion p (head B i j)

omit [NeZero B] in
theorem jac_nonneg (p : Site B) : 0 ≤ jac p := abs_nonneg _

omit [NeZero B] in
theorem jac_le (p : Site B) : jac p ≤ 1 := abs_sin_le_one _

theorem cos_neg (h : 2 ∣ B) (i : ZMod B) : cos (node (-i)) = cos (node i) := by
  have he := (phase_step ((i,0) : Site B)).1
  have hf := (phase_step (-((i,0) : Site B))).1
  rw [Duet.neg_left,Complex.conj_re,he] at hf
  rw [(trig h _).1,(trig h _).1]
  exact hf.symm

theorem jac_neg (h : 2 ∣ B) (p : Site B) : jac (-p) = jac p := by
  apply (sq_eq_sq₀ (jac_nonneg _) (jac_nonneg _)).mp
  simp only [jac,Prod.snd_neg,sq_abs]
  have he := sin_sq_add_cos_sq (node (-p.2))
  rw [cos_neg h] at he
  linarith only [he,sin_sq_add_cos_sq (node p.2)]

theorem Low.neg (h : 2 ∣ B) (hp : Low δ U p) : Low δ U (-p) := by
  rw [Low,jac_neg h,Duet.reflect]
  exact hp

theorem tip_trig (hB : 4 ∣ B) :
    cos (node (Duet.tip B).1) = 0 ∧ sin (node (Duet.tip B).1) = 1 ∧
    cos (node (Duet.tip B).2) = 1 ∧ sin (node (Duet.tip B).2) = 0 := by
  have he : 2 ∣ B := dvd_trans (by decide : 2 ∣ 4) hB
  have hb : 0 < B := NeZero.pos B
  have hx : angle ((B/4 : ℕ) : ZMod B) = π/2 := by
    rw [angle,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have ht : (4:ℝ)*(B/4:ℕ) = B := by exact_mod_cast Nat.mul_div_cancel' hB
    have hl : 0 < (B:ℝ) := by exact_mod_cast hb
    field_simp
    linarith
  simp only [(trig he _).1,(trig he _).2,Duet.tip,Chords.c,Chords.s,hx]
  simp [angle]

theorem head_band (hB : 4 ∣ B) (i j : ZMod B) :
    Duet.band (head B i j) = cos (π/2 + node i) + cos (node j) - 1 := by
  have he : 2 ∣ B := dvd_trans (by decide : 2 ∣ 4) hB
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tip_trig hB
  simp only [node_band he,head,Prod.fst_add,Prod.snd_add,(add_trig he _ _).1,
    cos_add,h₁,h₂,h₃,h₄,cos_pi_div_two,sin_pi_div_two]
  ring

theorem head_jac (hB : 4 ∣ B) (i j : ZMod B) : jac (head B i j) ≤ |node j| := by
  have he : 2 ∣ B := dvd_trans (by decide : 2 ∣ 4) hB
  obtain ⟨_,_,h₃,h₄⟩ := tip_trig hB
  simp only [jac,head,Prod.snd_add,(add_trig he _ _).2,sin_add,h₃,h₄,zero_mul,one_mul,zero_add]
  exact abs_sin_le_abs

omit [NeZero B] in
theorem other_eq (p : Site B) (i j : ZMod B) : other p i j = -(p+(i,j)) := by
  unfold other last head
  abel

theorem other_band (h : 2 ∣ B) (p : Site B) (i j : ZMod B) :
    Duet.band (other p i j) = base p i + (cos (node p.2 + node j) - cos (node p.2)) := by
  rw [other_eq,Duet.reflect,node_band h]
  simp only [Prod.fst_add,Prod.snd_add,(add_trig h _ _).1,base]
  ring

theorem other_jac (h : 2 ∣ B) (p : Site B) (i j : ZMod B) :
    jac p ≤ jac (other p i j) + |node j| := by
  rw [other_eq,jac_neg h,jac,jac,Prod.snd_add,(add_trig h _ _).2]
  have he := abs_sin_sub_sin_le (node p.2 + node j) (node p.2)
  rw [add_sub_cancel_left] at he
  exact (abs_sub_abs_le_abs_sub ..).trans (by rw [abs_sub_comm]; exact he) |>
    sub_le_iff_le_add'.mp

end Scatter
end Moat
