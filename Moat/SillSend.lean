module

public import Moat.SillSplit

/-! # Size, angular support and square sum of the positive list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sill
open Moat.Chords Moat.Shear Moat.Spectral Moat.Plateau
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
variable {o : Bool} {i j : Site L} {w a u R H : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)
variable {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}

omit [NeZero L] in
theorem live (hk : send α Z Y m o j k ≠ 0) :
    m k ≠ 0 ∧ front Z Y j k ≠ 0 :=
  ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hk),right_ne_zero_of_mul hk⟩

theorem send_sq (h : Plateau.Window s r ε Z) (hα : 0 < α) (he : 0 ≤ ε)
    (hh : 2*(r+16*s) ≤ ε*α) (hm : Across.UnitMask m)
    (hf : ∀ k, m k ≠ 0 → ∀ o, α ≤ jac o k) (o : Bool) (k : Site L) :
    ∑ j, (send α Z 𝒴 m o j k)^2 ≤ (1+ε)*π*jac o k := by
  have hn : 0 ≤ (1+ε)*π*jac o k := by unfold jac; positivity
  refine le_trans ?_ (mul_le_of_le_one_right hn (front_sq h.frame.pos h.pos k))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hk : send α Z 𝒴 m o j k = 0
  · rw [hk,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hn (sq_nonneg _)
  obtain ⟨ha,hj⟩ := live hk
  have hi := compare he o ((gap_comm j k).trans_le ((front_live h hj).2.trans hh))
  rw [show toll α o k = 4*π*jac o k by rw [toll,max_eq_right (hf k ha o)]] at hi
  rw [send,mul_pow,mul_pow,div_pow,root_sq hα]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hg := (Screen.unit_sq (hm k).1 (hm k).2).trans (hm k).2
  exact (mul_le_of_le_one_right (by have := toll_pos hα o j;positivity) hg).trans
    (by linarith only [hi])

def amp (C : ℝ) (Y : Finset (Site L)) := 1024*(2*C)*Plateau.level Y
def envelope (C : ℝ) := (1024*(2*C))^2*(2*16384^2)

theorem send_packet (h : Plateau.Window s r ε Z) (hα : 0 < α) (hα' : α ≤ 1)
    (hd : 0 < d) (hd' : d ≤ s) (hr : 2*(r+16*s) ≤ t)
    (hm : Across.UnitMask m) (hC : 0 < C)
    (hc : Jet.Smooth d C (fun _ => True) m) (o : Bool) :
    Patchwork.Packet d t (amp C 𝒴) (2*(𝒴).card) (envelope C) (send α Z 𝒴 m o) := by
  refine multiply (G:=fun j k => root α o j/2*m k) (front_packet h hd hd' hr)
    (by positivity : 0 < 2*C) (fun j k => mul_nonneg (half_pos (root_pos hα o j)).le (hm k).1)
    (fun j => ?_) le_rfl
  exact (Plateau.scale hc (half_pos (root_pos hα o j)).le).enlarge hd
    (mul_le_mul_of_nonneg_right (by linarith only [root_le hα' o j]) hC.le)

end Sill
end Moat
