module

public import Moat.PatchForm
public import Moat.PatchSeries

/-! # Comparison of the original packet test with the extension down to the innermost scale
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
variable {u : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}
variable {K a b : ℝ} {j m : ℕ}

def total (α B K : ℝ) := 128*B*K + 10^7*gain α*budget α B

theorem budget_pos (α : ℝ) (hb : 0 ≤ B) : 0 ≤ budget α B :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (factor_min _))) hb

theorem total_pos (α : ℝ) (hb : 0 ≤ B) (hk : 1 ≤ K) : 0 ≤ total α B K := by
  have := budget_pos α hb
  have := gain_pos α
  unfold total
  positivity

theorem merge (L : ℕ) (α : ℝ) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (ht : 0 < t) (htd : t ≤ d) (hr : r ≤ K^2*d) (hE : 0 ≤ E) :
    4*price L B d r t E + 10^7 * gain α * (budget α B/d) * t * (t+E) * √(volume L) ≤
      total α B K*√(volume L)*t*(√(t/d)+E/d) := by
  have hd := ht.trans_le htd
  have hq : √(r*t) ≤ d*K*√(t/d) := by
    refine sqrt_le_iff.mpr ⟨by positivity,(mul_le_mul_of_nonneg_right hr ht.le).trans_eq ?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
  have hs : t/d ≤ √(t/d) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity),sq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hd).mpr htd)
  have he : √(r*t)+E ≤ d*K*(√(t/d)+E/d) := by
    rw [mul_add,show d*K*(E/d) = K*E by field_simp]
    exact add_le_add hq (le_mul_of_one_le_left hE hK)
  have hm : t+E ≤ d*(√(t/d)+E/d) := by
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    exact add_le_add (by rw [mul_comm];exact (div_le_iff₀ hd).mp hs) le_rfl
  have := budget_pos α hB
  have := gain_pos α
  rw [price,total,add_mul,add_mul,add_mul]
  apply add_le_add
  · convert mul_le_mul_of_nonneg_left he
      (show 0 ≤ 128*B*(t/d)*√(volume L) by positivity) using 1
    · ring
    · field_simp
  · convert mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 10^7*gain α*(budget α B/d)*t*√(volume L) by positivity) using 1
    · ring
    · field_simp

variable (hu : ∀ o, Packet d r X P B (u o)) (hw : ∀ o, Packet d r Y Q B (w o))
    (he : Ends α η A u w) (hK : 1 ≤ K) (hdr : d ≤ r) (hr : r ≤ K^2*d) (hd : d ≤ 1/100)
    (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E) (hh : 0 < h) (hl : 1 ≤ h*L)
include hu hw he hK hdr hr hd hm hE hn hh hl

theorem bottom (hψ : State σ N ψ) (ht : h ≤ t) (htd : t ≤ d) :
    Side.Charged (bundle ψ M (source (couple u w) - target α (slope d X Y) h (couple u w)))
      ψ (shell L t) (total α B K*√(volume L)*t*(√(t/d)+E/d)) := by
  have hb := (hu false).nonneg
  have hd₀ := (hu false).scale
  have ht' := htd.trans hd
  have ht₀ := hh.trans_le ht
  have hn' : (N:ℝ) ≤ E^2*volume L := le_trans
    (le_add_of_nonneg_right (div_nonneg (kinetic_nonneg _) (sq_nonneg _))) hn
  have h₁ := release hu hw hψ hm hE hn' ht₀ ht' (htd.trans hdr)
    (hl.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  have h₂ := low (paired hu hw he) (crowded hu hw) (div_nonneg (budget_pos α hb) hd₀.le)
    (fixed_cost hu hw α) hψ hm hE hn hh hl (slope_pos hu hw) (smooth_pair hu hw)
    ht htd (by linarith)
  exact (h₁.gap h₂).increase (merge L α hb hK ht₀ htd hr hE)

theorem center (hψ : State σ N ψ) (hj : 4^j*h ≤ d) :
    |Spectral.level (bundle ψ M (source (couple u w) -
      target α (slope d X Y) h (couple u w))) (4^j*h)| ≤
    total α B K*√(volume L)*h*(1+E/d)*√N +
      8*(total α B K*√(volume L))*((2+E/d*√j)*√(kinetic ψ)) := by
  have ht := total_pos α (hu false).nonneg hK
  have hd₀ := (hu false).scale
  apply small_chain hh hj (by positivity) (by positivity)
    (gap_sym (source_sym (paired hu hw he) M ψ) (target_sym α (slope d X Y) h (couple u w) M ψ)) hψ
  intro i hi
  exact bottom hu hw he hK hdr hr hd hm hE hn hh hl hψ
    (le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num)))
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hh.le).trans hj)

end Patchwork
end Moat
