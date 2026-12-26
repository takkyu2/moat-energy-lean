module

public import Moat.FourLegWeighted

/-! # Orthogonality of assignments with four distinct leg classes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourLeg
open Graft
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε : ℝ} {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]
def marked (m : Site L → ℕ) (A : Array4 L ℝ) :=
  ∀ k l p q, A k l p q ≠ 0 → m k = 1 ∧ m l = 2 ∧ m p = 3 ∧ m q = 4

omit [NeZero L] in
theorem marked_eq {m : Site L → ℕ} (h : marked m A) (ha : A k l p q ≠ 0) :
    sym A k l p q = A k l p q := by
  let B : Array4 L ℝ := fun i j u v =>
    if m i = 1 ∧ m j = 2 ∧ m u = 3 ∧ m v = 4 then A i j u v else 0
  have he : A = B := by
    funext i j u v; unfold B
    split
    · rfl
    rename_i hn
    exact not_ne_iff.mp (fun hh => hn (h i j u v hh))
  obtain ⟨hk,hl,hp,hq⟩ := h _ _ _ _ ha
  rw [he]
  simp only [sym,ends,cd,Pi.add_apply,pair_apply,six_apply,B,hk,hl,hp,hq]
  norm_num

omit [NeZero L] in
theorem squares {m : Site L → ℕ} (h : marked m A) : sqr (sym A) = sym (sqr A) := by
  have he : mul (sym A) A = sqr A := by
    funext k l p q
    unfold mul sqr
    by_cases ha : A k l p q = 0
    · simp [ha]
    rw [marked_eq h ha,sq]
  conv_lhs => unfold sqr; simp only [sq]
  change mul (sym A) (sym A) = _
  rw [mul_sym (symm A),he]

omit [NeZero L] in
theorem missing {m : Site L → ℕ} (h : ∀ k l p q, B k l p q ≠ 0 → m p = 5)
    (hk : m k ≠ 5) (hl : m l ≠ 5) (hp : m p ≠ 5) (hq : m q ≠ 5) :
    sym B k l p q = 0 := by
  have he (i j u v : Site L) (hh : m u ≠ 5) : B i j u v = 0 :=
    not_ne_iff.mp fun hb => hh (h i j u v hb)
  simp only [sym,ends,cd,Pi.add_apply,pair_apply,six_apply,he _ _ _ _ hk,he _ _ _ _ hl,
    he _ _ _ _ hp,he _ _ _ _ hq,add_zero]

omit [NeZero L] in
theorem incompatible {m : Site L → ℕ} (h : marked m A)
    (hb : ∀ k l p q, B k l p q ≠ 0 → m p = 5) :
    ∀ k l p q, sym A k l p q * sym B k l p q = 0 := by
  have he : mul (sym B) A = 0 := by
    funext k l p q
    change sym B k l p q * A k l p q = 0
    by_cases ha : A k l p q = 0
    · rw [ha,mul_zero]
    obtain ⟨hk,hl,hp,hq⟩ := h _ _ _ _ ha
    rw [missing hb (by omega : m k ≠ 5) (by omega : m l ≠ 5)
      (by omega : m p ≠ 5) (by omega : m q ≠ 5),zero_mul]
  intro k l p q
  rw [mul_comm]
  change mul (sym B) (sym A) k l p q = 0
  rw [mul_sym (symm B),he]
  simp only [sym,ends,pair,six_apply,Pi.add_apply,ab,cd,Pi.zero_apply,add_zero]

end FourLeg
end Moat
