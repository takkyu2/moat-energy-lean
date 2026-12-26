module

public import Moat.FacetFar

/-! # Charge a separated pair without an angular integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}

def wide (L N : ℕ) (d p t : ℝ) :=
  10^18*√t*(t/(d*p)*√(volume L) + 1/(d*p)*√N)

theorem wide_pos (L N : ℕ) (hd : 0 < d) (hp : 0 < p) (ht : 0 < t) :
    0 ≤ wide L N d p t := by unfold wide volume;positivity

theorem comm (hd : 0 < d) (hp : 0 < p) (ht : 0 < t) (hL : 1 ≤ t*L)
    (hT : T ⊆ shell L t) (hr : 0 < r) (hrt : r ≤ t) :
    (10^10*r/(d*p))^2 * (8*T.card) ≤ (10^18*√t*(t/(d*p)*√𝑉))^2 := by
  have hv := volume_pos L
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ 10^10*r/(d*p))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by positivity)) (by positivity)) 2)
      (mul_le_mul_of_nonneg_left (shell_count ht.le hL hT) (by norm_num : (0:ℝ) ≤ 8))
      (by positivity) (by positivity)).trans ?_
  simp only [mul_pow,div_pow,sq_sqrt ht.le,sq_sqrt hv.le]
  field_simp
  norm_num

theorem normal (hψ : State rep N ψ) (hd : 0 < d) (hp : 0 < p)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hr : 0 < r) (hz : Sized r Z) (T : Finset (Site L)) :
    (10^10*r/(d*p))^2 * (2*((shell L (3*t)).card:ℝ)/Z.card * occ ψ T) ≤
      (10^18*√t*(1/(d*p)*√N))^2 := by
  have hx := hz.1
  have hl := (sqrt_le_iff.mp (hz.loss hr ht hL)).2
  rw [div_pow,mul_pow,sq_sqrt ht.le] at hl
  rw [mul_div_assoc (2:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)) (occ_le hψ T)
    (occ_nonneg ψ T) (by positivity)) (sq_nonneg _)).trans ?_
  simp only [div_pow,mul_pow,sq_sqrt ht.le,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  norm_num
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

theorem flat (f : Scales σ d p b) (hψ : State rep N ψ) (hM : Free M)
    (ht : 0 < t) (hL : 1 ≤ t*L) (hr : 0 < r) (hrt : r ≤ t) (hz : Padded r Z)
    (W : VectorMask L (CenterIndex d) (CenterIndex d))
    (hw : ∀ l ∈ shell L (3*t), ∀ q ∈ shell L t,
      (∑ i, ∑ j, |clip (far p) W i j l q|) ≤ 10^10*r/(d*p)) :
    Charged (bundle ψ (keep M (far p)) (smear Z W)) ψ (shell L t) (wide L N d p t) := by
  rw [on_box]
  intro S T hs ht'
  obtain ⟨hz,Y,hy⟩ := hz
  have hh : ∀ k ∈ S, ∀ z ∈ Z, k+z ∈ shell L (3*t) := fun k hk =>
    pushed (Z:=Z) (fun w h => ⟨(hz.2.1 w h).1.trans hrt,(hz.2.1 w h).2.trans hrt⟩) k (hs hk)
  have he := sharp_smear (T:=T) hψ.unit hM hy _ hh
    (fun l hl q hq => hw l hl q (ht' hq))
  have hp := f.hp
  have hd := f.hd
  have hc := wide_pos L N hd hp ht
  have ho := occ_nonneg ψ S
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ho]
  rw [mul_add] at he
  refine he.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (comm hd hp ht hL ht' hr hrt) (normal hψ hd hp ht hL hr hz T)).trans ?_) ho)
  rw [wide,mul_add,add_sq]
  linarith only [show 0 ≤ 2*(10^18*√t*(t/(d*p)*√𝑉))*(10^18*√t*(1/(d*p)*√N)) by positivity]

end Facet
end Moat
