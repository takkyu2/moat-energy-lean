module

public import Moat.PatchLedger

/-! # Uniform control of the central error, with adjustable remaining width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Ascent
variable {x z a b ε β δ : ℝ} {m n j : ℕ}
variable {N : ℕ} {ψ : Wave (Site L)} {h D U V H c : ℝ}

def fees (D U V c a b z : ℝ) :=
  20*D*(1+c/b) + 2*U*(a/b)*z^2 + 2*V*z

theorem expense (s : Zone x z) (hb : 0 < b) (ha : 0 < a)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hj : √(j:ℝ) ≤ 2*z^2) (hh' : h ≤ 4*(x^3/z))
    (hn : √N ≤ c*x^2*√(volume L)) (hk : √(kinetic ψ) ≤ c*x^5/z*√(volume L)) :
    charge L N (kinetic ψ) D U V h (c*x^2) (b*x^2*z^2) (a*x^2*z^2) j ⌈z^4⌉₊ ⌈z^2⌉₊ ≤
      c*fees D U V c a b z * (x^5/z)*volume L := by
  have hx := s.pos
  have hz := s.zpos
  have hv := volume_pos L
  obtain ⟨hq,hr⟩ := ratios s hb hc hj
  have h₁ := length s.one
  have h₂ := count s.one
  have he : a*x^2*z^2/(b*x^2*z^2) = a/b := by field_simp
  rw [charge,he]
  calc
    _ ≤ D*√(volume L)*(4*(x^3/z))*(1+c/b)*(c*x^2*√(volume L)) +
        8*(D*√(volume L))*((2+2*(c/b))*(c*x^5/z*√(volume L))) +
        U*(a/b)*√(volume L)*(2*z^2*(c*x^5/z*√(volume L))) +
        V*√(volume L)*(2*z*(c*x^5/z*√(volume L))) := by gcongr
    _ = _ := by
      rw [fees]
      conv => rhs; arg 2; rw [←sq_sqrt hv.le]
      ring

theorem tiny_fee (hz : 1 ≤ z) (hb : 0 < b) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (ha : √H*c*(2*U*(a/b)) ≤ t/2)
    (hf : √H*c*(20*D*(1+c/b)+2*V) ≤ t/2*z) :
    √H*c*fees D U V c a b z ≤ t*z^2 := by
  have hz' := zero_le_one.trans hz
  have hx := le_mul_of_one_le_right (by positivity : 0 ≤ √H*c*(20*D*(1+c/b))) hz
  unfold fees
  linarith only [hx,mul_le_mul_of_nonneg_right hf hz',mul_le_mul_of_nonneg_right ha (sq_nonneg z)]

theorem paid (s : Zone x z) (hb : 0 < b) (ha : 0 < a)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hj : √(j:ℝ) ≤ 2*z^2) (hh' : h ≤ 4*(x^3/z))
    (hn : √N ≤ c*x^2*√(volume L)) (hk : √(kinetic ψ) ≤ c*x^5/z*√(volume L))
    (hw : √H*c*(2*U*(a/b)) ≤ t/2)
    (hf : √H*c*(20*D*(1+c/b)+2*V) ≤ t/2*z) :
    √(H/(x^2*z^2)) *
      charge L N (kinetic ψ) D U V h (c*x^2) (b*x^2*z^2) (a*x^2*z^2) j ⌈z^4⌉₊ ⌈z^2⌉₊ ≤
    t*x^4*volume L := by
  have hx := s.pos
  have hz := s.zpos
  have hv := volume_pos L
  refine (mul_le_mul_of_nonneg_left (expense s hb ha hc hD hU hV hj hh' hn hk)
    (sqrt_nonneg (H/(x^2*z^2)))).trans ?_
  rw [sqrt_div hH,sqrt_mul (sq_nonneg _),sqrt_sq hx.le,sqrt_sq hz.le]
  convert mul_le_mul_of_nonneg_right (tiny_fee s.one hb hc hD hw hf)
    (show 0 ≤ x^4/z^2*volume L by positivity) using 1 <;> field_simp

end Patchwork
end Moat
