module

public import Moat.PatchTrim

/-! # Summing a square-root gain in the radius with a separate normal cost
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
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {K : Square L} {G a b H : ℝ} {j m : ℕ}

open Moat.Spectral in
theorem chain (hh : 0 < h) (hd : 0 < d) (hG : 0 ≤ G) (ha : 0 ≤ a)
    (hk : Spectral.Symmetric K)
    (hj : ∀ i : ℕ, i ≤ j →
      Side.Charged K ψ (shell L (4^i*h)) (G*(4^i*h)*(√(4^i*h/d)+a))) :
    |Spectral.level K (4^j*h)-Spectral.level K h| ≤
      8*G*(2*√(4^j*h/d)*√(kinetic ψ)+a*∑ i ∈ range j, √(Spectral.slice ψ h i)) := by
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    have hc := hj _ le_rfl
    have ht : 0 < 4^j*h := by positivity
    rw [pow_succ',mul_assoc] at hc
    have he := local_step hc hk (by positivity) ht
    have hs := sqrt_le_sqrt (kineticOn_le ψ (outside L (4^j*h)))
    have hx : √(4*(4^j*h)/d) = 2 * √(4^j*h/d) := by
      rw [mul_div_assoc,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by
        rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
    have hi := ih (fun i hi => hj _ (Nat.le_succ_of_le hi))
    rw [pow_succ',mul_assoc,sum_range_succ,hx]
    rw [hx] at he
    refine (abs_sub_le _ (Spectral.level K (4^j*h)) _).trans ((add_le_add he hi).trans ?_)
    have hb : 2*(G*(4*(4^j*h))*(2*√(4^j*h/d)+a)) *
        (√(kineticOn ψ (outside L (4^j*h)))/(4^j*h)) =
      8*G*((2*√(4^j*h/d)+a)*√(kineticOn ψ (outside L (4^j*h)))) := by field_simp; ring
    rw [hb,Spectral.slice]
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ G*√(4^j*h/d) by positivity)]

theorem small_chain (hh : 0 < h) (hd : 4^j*h ≤ d) (hG : 0 ≤ G) (ha : 0 ≤ a)
    (hk : Spectral.Symmetric K) (hψ : State σ N ψ)
    (hj : ∀ i : ℕ, i ≤ j →
      Side.Charged K ψ (shell L (4^i*h)) (G*(4^i*h)*(√(4^i*h/d)+a))) :
    |Spectral.level K (4^j*h)| ≤ G*h*(1+a)*√N + 8*G*((2+a*√j)*√(kinetic ψ)) := by
  have hd₀ := lt_of_lt_of_le (by positivity : (0:ℝ) < 4^j*h) hd
  have ht : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hc (u : ℝ) (hu : u ≤ d) : √(u/d) ≤ 1 :=
    (sqrt_le_sqrt ((div_le_one hd₀).mpr hu)).trans_eq sqrt_one
  have he := hj 0 (Nat.zero_le _)
  simp only [pow_zero,one_mul] at he
  have hm : |Spectral.level K h| ≤ G*h*(1+a)*√N :=
    (he _ _ (subset_refl _) (subset_refl _)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hc h (ht.trans hd)) le_rfl)
        (by positivity)) (sqrt_le_sqrt (occ_le hψ _)) (sqrt_nonneg _) (by positivity))
  refine (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub ..).trans
    (chain hh hd₀ hG ha hk hj))).trans (add_le_add hm ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,mul_assoc a]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (slice_sum hh ψ j) ha)
  simpa using mul_le_mul_of_nonneg_left (hc _ hd) (by norm_num : (0:ℝ) ≤ 2)

end Patchwork
end Moat
