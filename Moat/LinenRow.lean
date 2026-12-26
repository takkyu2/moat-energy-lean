module

public import Moat.AvensCenter

/-! # Fourier rows of the simultaneous translates of a pair frame
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linen
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z k m l v i q t : Site L} {r a d : ℝ}
    {Z W : Finset (Site L)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 900000

def base (Z : Finset 𝑲) (t x : 𝑲) : ℂ := (Axial.pair Z (0,t) x:ℂ)

def row (Z : Finset 𝑲) (t z : 𝑲) := fourier (base Z t) z

def size (Z : Finset 𝑲) (z : 𝑲) := √(∑ t, ‖row Z t z‖^2)

theorem size_nonneg (Z : Finset 𝑲) (z : 𝑲) : 0 ≤ size Z z := sqrt_nonneg _

theorem size_sq (Z : Finset 𝑲) (z : 𝑲) : size Z z ^ 2 = ∑ t, ‖row Z t z‖^2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem base_move (Z : Finset 𝑲) (t i x : 𝑲) :
    (Axial.pair Z (i,i+t) x:ℂ) = base Z t (x-i) := by
  simp only [base,Axial.pair,entry,sub_zero,sub_add_eq_sub_sub]

theorem diagonal {M : Type} [AddCommMonoid M] (f : 𝑱 → M) :
    ∑ j, f j = ∑ t, ∑ i, f (i,i+t) := by
  rw [Fintype.sum_prod_type,sum_comm (f:=fun t i => f (i,i+t))]
  exact sum_congr rfl fun i _ => (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl).symm

theorem column {F : Type} [AddCommMonoid F] (g : ℂ → F) (Z : Finset 𝑲) (x : 𝑲) :
    ∑ j, g (Axial.pair Z j x) = ∑ t, ∑ k, g (base Z t k) := by
  rw [diagonal]
  exact sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.subLeft x) _ _
    (fun i => by rw [base_move];rfl)

theorem mass (h : Frame r Z) : (∑ z, size Z z ^ 2) = 1 := by
  simp only [size_sq,row]
  rw [sum_comm]
  simp_rw [parseval]
  rw [←column (fun c => ‖c‖^2) Z 0]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Axial.double_sum h]

theorem difference (Z : Finset 𝑲) (q : 𝑲) :
    (∑ z, ‖phase z q - 1‖^2 * size Z z ^ 2) =
      ∑ j, (Axial.pair Z j q - Axial.pair Z j 0)^2 := by
  have he (t z : 𝑲) :
      fourier (fun x => base Z t (x+q)-base Z t x) z =
        (phase z q - 1)*row Z t z := by
    rw [sub_mul,one_mul,row,←smul_eq_mul,←fourier_shift]
    simp only [fourier,smul_sub,sum_sub_distrib]
  simp only [size_sq,mul_sum,←mul_pow,←norm_mul,←he]
  rw [sum_comm,diagonal]
  simp_rw [parseval]
  symm
  refine sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.subLeft 0) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply,show 0-x+q = q-x by abel]
  rw [←base_move Z t x q,←base_move Z t x 0]
  simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem change (h : Frame r Z) (q : 𝑲) :
    (∑ z, ‖phase z q - 1‖^2 * size Z z ^ 2) ≤ 4*(10^10*gap q 0/r) := by
  rw [difference]
  exact Avens.shift h q 0

end Linen
end Moat
