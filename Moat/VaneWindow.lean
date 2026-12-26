module

public import Moat.VaneSplit
public import Moat.SieveGate

/-! # The shifted total filter retains its norm, plateau and support
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

theorem reverse (X : Finset (Site L)) (n : ℕ) (f : Site L → ℝ) :
    Tray.level X f n = Cloud.soften (X.image Neg.neg) f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [Tray.level_succ,Cloud.soften,Cloud.avg,card_image_of_injective _ neg_injective,
      sum_image (neg_injective.injOn)]
    simp only [ih,sub_neg_eq_add]

theorem bound (hx : 0 < (X.card:ℝ)) (hf : Sieve.Bounded f) (n : ℕ) :
    Sieve.Bounded (Tray.level X f n) := by
  have hv : 0 < ((X.image Neg.neg).card:ℝ) := by rw [card_image_of_injective _ neg_injective];exact hx
  rw [reverse]
  refine ⟨Cloud.soften_unit _ hf.unit n,fun x => (sum_le_sum fun y _ => ?_).trans (hf.price x)⟩
  rw [Cloud.soften_packet,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (Cloud.brick_le hv x y))

theorem values (hz : Plateau.Window s r ε Z) (hx : 0 < (X.card:ℝ))
    (ht : ∀ x ∈ X, gap x 0 ≤ t) (n : ℕ) :
    Sieve.Bounded (window X n Z 𝒴 𝒲) ∧
    (∀ k, gap k 0+2*n*t ≤ 4*s → window X n Z 𝒴 𝒲 k = 1) ∧
    (∀ k, 3*(r+16*s)+2*n*t < gap k 0 → window X n Z 𝒴 𝒲 k = 0) := by
  refine ⟨bound hx (Sieve.gate hz) n,fun k hk => Tray.level_same hx ht ?_,
    fun k hk => Tray.level_same hx ht ?_⟩
  · exact fun p hp => (Plateau.values hz).2.1 p (by linarith only [hp,hk,gap_tri p k 0])
  exact fun p hp => (Plateau.values hz).2.2 p
    (by linarith only [hp,hk,gap_tri k p 0,gap_comm k p])

theorem soft (hz : Plateau.Window s r ε Z)
    (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(u*L)) (n : ℕ) :
    Tray.Soft d 1 n (window 𝒳 n Z 𝒴 𝒲) := by
  refine Tray.soften hu hu' hd hh (fun k => ?_) n
  have h := (Plateau.values hz).1 k
  exact (Screen.unit_sq h.1 h.2).trans h.2

end Vane
end Moat
