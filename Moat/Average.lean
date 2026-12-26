module

public import Moat.Factor

/-! # Averaging the total momentum by displacing only one leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {ψ : Wave (Site L)} {N : ℕ} {u : Repulsion} {M : Tag L} {a b : ℝ}
    {S T R B Z : Finset (Site L)}

def shiftSet (Z : Finset (Site L)) (k : Site L) := Z.image (k + ·)
def changeLeg (Z : Finset (Site L)) (f : Square L) (l k : Site L) :=
  if l ∈ shiftSet Z k then f k l else 0
def smooth (Z : Finset (Site L)) (f g : Square L) (k q : Site L) :=
  (∑ z ∈ Z, f k (k+z)*g (k+z) q) / Z.card

omit [NeZero L] in
theorem shift_inj (k : Site L) : Set.InjOn (k + ·) (Z : Set (Site L)) :=
  fun _ _ _ _ h => add_left_cancel h

omit [NeZero L] in
theorem changeLeg_hit (f : Square L) (k : Site L) {z : Site L} (hz : z ∈ Z) :
    changeLeg Z f (k+z) k = f k (k+z) := by
  exact ite_eq_left (show k+z ∈ shiftSet Z k from mem_image_of_mem (k + ·) hz)

omit [NeZero L] in
theorem move_sum (Z : Finset (Site L)) (f g : Square L) (k q : Site L)
    (hk : ∀ z ∈ Z, k+z ∈ B) :
    smooth Z f g k q = factored B (changeLeg Z f) g Z.card k q := by
  have hs : shiftSet Z k ⊆ B := image_subset_iff.mpr hk
  rw [smooth,factored,←sum_subset hs (fun l _ hl => by simp [changeLeg,hl])]
  rw [shiftSet,sum_image (shift_inj k)]
  exact congrArg (· / (Z.card:ℝ)) (sum_congr rfl fun z hz => by
    simp only [changeLeg_hit f k hz])

omit [NeZero L] in
theorem move_bound (Z : Finset (Site L)) (f : Square L) (k : Site L)
    (hk : ∀ z ∈ Z, k+z ∈ B) (hf : ∀ z ∈ Z, |f k (k+z)| ≤ a) :
    ∑ l ∈ B, (changeLeg Z f l k)^2 ≤ Z.card * a^2 := by
  have hs : shiftSet Z k ⊆ B := image_subset_iff.mpr hk
  rw [←sum_subset hs (fun l _ hl => by simp [changeLeg,hl]),shiftSet,sum_image (shift_inj k)]
  have hh := sum_le_card_nsmul Z (fun z => (changeLeg Z f (k+z) k)^2) (a^2) (by
    intro z hz
    simpa only [changeLeg_hit f k hz,sq_abs]
      using pow_le_pow_left₀ (abs_nonneg _) (hf z hz) 2)
  rwa [nsmul_eq_mul] at hh

theorem smooth_bound (h : State u N ψ) (ht : Solo M) (hz : 0 < (Z.card:ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : Square L) (hc : ∀ k ∈ R, ∀ z ∈ Z, k+z ∈ B)
    (hf : ∀ k ∈ R, ∀ z ∈ Z, |f k (k+z)| ≤ a) (hg : ∀ l ∈ B, ∀ q ∈ R, |g l q| ≤ b) :
    Priced (paired ψ M (smooth Z f g)) ψ N R (√((B.card:ℝ)/Z.card)*a*b) := by
  intro S T hs ht'
  rw [paired_congr (fun k hk q _ => move_sum Z f g k q (hc k (hs hk)))]
  exact factored_bound h ht B _ _ hz ha hb
    (fun k hk => move_bound _ _ k (hc k (hs hk)) (hf k (hs hk)))
    (fun i hi q hq => hg _ hi q (ht' hq))

def avg (Z : Finset (Site L)) (U : Site L → ℝ) (P : Site L) :=
  (∑ z ∈ Z, U (P+z))/Z.card

def lifted (Z : Finset (Site L)) (U : Site L → ℝ) (k q : Site L) := avg Z U (k+q)

omit [NeZero L] in
theorem lifted_smooth (Z : Finset (Site L)) (U : Site L → ℝ) :
    lifted Z U = smooth Z (fun _ _ => 1) (fun l q => U (l+q)) := by
  funext k q
  simp only [lifted,avg,smooth,one_mul,add_right_comm k q]

omit [NeZero L] in
theorem lifted_sym (Z : Finset (Site L)) (U : Site L → ℝ) : Symmetric (lifted Z U) := by
  intro k q
  rw [lifted,add_comm,lifted]

theorem lifted_kill (h : Fits .hard ψ) (M : Tag L) (Z : Finset (Site L)) (U : Site L → ℝ) :
    rect (paired ψ M (lifted Z U)) univ univ = 0 :=
  kill_bill h M (avg Z U)

theorem lifted_bound (h : State u N ψ) (ht : Solo M) (hz : 0 < (Z.card:ℝ))
    {U : Site L → ℝ} (hu : ∀ P, |U P| ≤ 1) :
    Priced (paired ψ M (lifted Z U)) ψ N univ (√(volume L/Z.card)) := by
  have he := smooth_bound (B := univ) (R := univ) h ht hz zero_le_one zero_le_one
    (fun _ _ => 1) (fun l q => U (l+q)) (fun _ _ _ _ => mem_univ _)
    (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => hu _)
  rw [lifted_smooth]
  simpa only [card_univ,card_site,Nat.cast_pow,volume,mul_one] using he

end Spectral
end Moat
