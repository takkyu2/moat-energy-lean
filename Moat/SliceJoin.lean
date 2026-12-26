module

public import Moat.SliceNorm

/-! # Bookkeeping bounds for any five small faces
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem merge (T₁ T₂ T₃ T₄ T₅ : Duet.Kernel L) :
    Duet.second (T₁+T₂+T₃+T₄+T₅) ≤ 16*(Duet.second T₁+Duet.second T₂+
      Duet.second T₃+Duet.second T₄+Duet.second T₅) := by
  linarith only [sum_bound (T₁+T₂+T₃+T₄) T₅,sum_bound (T₁+T₂+T₃) T₄,
    sum_bound (T₁+T₂) T₃,sum_bound T₁ T₂,second_pos T₃,second_pos T₄,second_pos T₅]

def remainder (Q : Site L) (A : Array4 L ℝ) :=
  face Q (both A) + face Q (bc A) + face Q (back A) + face Q (across A) + face Q (along A)

theorem rem_bound (hb : Duet.second (face Q (both A)) ≤ b)
    (hc : Duet.second (face Q (bc A)) ≤ c) (hd : Duet.second (face Q (back A)) ≤ d)
    (he : Duet.second (face Q (across A)) ≤ a) (hf : Duet.second (face Q (along A)) ≤ t) :
    Duet.second (remainder Q A) ≤ 16*(b+c+d+a+t) :=
  (merge ..).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hb hc) hd) he) hf) (by norm_num))

theorem six_rem (Q : Site L) (A : Array4 L ℝ) :
    face Q (six A) = face Q A + remainder Q A := by
  rw [six_face,remainder];abel

theorem row_eq (Q : Site L) (A : Array4 L ℝ) :
    row Q A = face Q A + swap (face Q A) + (remainder Q A + swap (remainder Q A)) := by
  funext p q
  simp only [row,six_rem,swap,Pi.add_apply]
  ring

end Slice
end Moat
