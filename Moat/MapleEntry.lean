module

public import Moat.AxialFourier

/-! # A translation modulus for the whole family of normalized windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

theorem pane_sq (h : Frame r Z) (k q : Site L) :
    ∑ i, (𝑷 Z (k-i) - 𝑷 Z (q-i))^2 ≤
      (1024*gap k q/r)*(2*(Z.card:ℝ)) := by
  have he (p : Site L) : ∑ i, 𝑷 Z (p-i) = (Z.card:ℝ) :=
    ((Equiv.subLeft p).sum_comp (𝑷 Z)).trans (Screen.soft_total h.pos 3)
  have hp (k : Site L) : 0 ≤ 𝑷 Z k := (soften_unit Z (base_unit Z) 3 k).1
  have hr := h.1
  rw [two_mul (Z.card:ℝ)]
  conv => rhs; arg 2; lhs; rw [←he k]
  conv => rhs; arg 2; rhs; rw [←he q]
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have hgap : gap (k-i) (q-i) ≤ 2*gap k q := by
    simpa only [sub_eq_add_neg] using gap_shift k q (-i)
  have hd := h.lip (k-i) (q-i)
  have hl := hd.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgap (by norm_num : (0:ℝ) ≤ 512)) hr.le).trans_eq
    (show 512*(2*gap k q)/r = 1024*gap k q/r by ring))
  have hu := abs_sub (𝑷 Z (k-i)) (𝑷 Z (q-i))
  rw [abs_of_nonneg (hp _),abs_of_nonneg (hp _)] at hu
  rw [←sq_abs,sq]
  exact mul_le_mul hl hu (abs_nonneg _) ((abs_nonneg _).trans hl)

theorem entries (h : Frame r Z) (k q : Site L) :
    ∑ i, (entry Z i k - entry Z i q)^2 ≤ 10^10*gap k q/r := by
  have hh := Axial.pos h
  have hr := h.1
  have hg := gap_nonneg k q
  simp only [entry,←mul_sub,mul_pow,inv_pow,sq_sqrt hh.le,←mul_sum]
  rw [inv_mul_le_iff₀ hh]
  have he := mul_le_mul_of_nonneg_left (Axial.lower h)
    (by positivity : 0 ≤ 1024*gap k q/r)
  apply (pane_sq h k q).trans
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,show 0 ≤ normSq Z*gap k q*r⁻¹ by positivity]

end Maple
end Moat
