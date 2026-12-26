module

public import Moat.Gram

/-! # Two-annihilation tests with independent auxiliary colors, (164) and (165)
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Dual

variable {X A I J : Type} [Fintype X] [Fintype A] [Fintype I] [Fintype J]

def B (ψ : Wave X) (f : A → I → X → ℂ) (g : A → J → X → ℂ) (v : A → I → J → Wave X) : ℝ :=
  ∑ x, ∑ i, ∑ j, (⟪v x i j,lower (g x j) (lower (f x i) ψ)⟫_ℂ).re

def D (ψ : Wave X) (f : A → I → X → ℂ) := ∑ x, ∑ i, ‖lower (f x i) ψ‖^2

def square (v : A → I → J → Wave X) := ∑ x, ∑ i, ∑ j, ‖v x i j‖^2

def extra (g : A → J → X → ℂ) (v : A → I → J → Wave X) :=
  ∑ x, ∑ i, ∑ j, ∑ l, ‖lower (g x l) (v x i j)‖^2

theorem D_nonneg (ψ : Wave X) (f : A → I → X → ℂ) : 0 ≤ D ψ f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem transfer (ψ : Wave X) (f : A → I → X → ℂ) {g : A → J → X → ℂ}
    (v : A → I → J → Wave X) {a : ℝ} (hg : ∀ x, RowBound (g x) a) :
    (B ψ f g v)^2 ≤ D ψ f * (a * square v + extra g v) := by
  let w (x : A) (i : I) := ∑ j, raise (g x j) (v x i j)
  have h : B ψ f g v = ∑ x, ∑ i, (⟪w x i,lower (f x i) ψ⟫_ℂ).re := by
    simp only [B,w,sum_inner,raise_adj,Complex.re_sum]
  rw [h]
  refine (re_array_bound w (fun x i => lower (f x i) ψ)).trans ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (D_nonneg ψ f)
  rw [square,extra,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => create_le (hg x) (v x i)

variable {M : ℝ} {g : A → J → X → ℂ}
    {T : A → I → J → Module.End ℂ (Wave X)}

def Bound (T : A → I → J → Module.End ℂ (Wave X)) (M : ℝ) : Prop :=
  ∀ (x : A) (φ : Wave X), ∑ i, ∑ j, ‖T x i j φ‖^2 ≤ M * ‖φ‖^2

def Separate (T : A → I → J → Module.End ℂ (Wave X)) (g : A → J → X → ℂ) : Prop :=
  ∀ (x : A) (i : I) (j l : J) (φ : Wave X),
    lower (g x l) (T x i j φ) = T x i j (lower (g x l) φ)

theorem extra_le (h : Bound T M) (hc : Separate T g) (ψ : Wave X) :
    extra g (fun x i j => T x i j ψ) ≤ M * D ψ g := by
  unfold extra D
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [hc x _ _ _ _]
  conv => lhs;arg 2; ext i; rw [sum_comm]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun l _ => h x _

omit [Fintype X] in
theorem square_le (h : Bound T M) {ψ : Wave X} (hu : ‖ψ‖ = 1) :
    square (fun x i j => T x i j ψ) ≤ Fintype.card A * M := by
  simpa only [hu,one_pow,mul_one,sum_const,card_univ,nsmul_eq_mul,square] using
    sum_le_sum (s := univ) (fun x _ => h x ψ)

theorem two_costs (h : Bound T M) (hc : Separate T g) (ψ : Wave X)
    (f : A → I → X → ℂ) {a : ℝ} (hg : ∀ x, RowBound (g x) a) :
    (B ψ f g (fun x i j => T x i j ψ))^2 ≤
      D ψ f * (a * square (fun x i j => T x i j ψ) + M * D ψ g) :=
  (transfer ψ f _ hg).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (extra_le h hc ψ)) (D_nonneg ψ f))

section Color
variable {K : Type} [Fintype K] {T' : A → I → J → Module.End ℂ (Wave (K × X))}

def copy (k : K) (f : A → I → X → ℂ) : A → I → K × X → ℂ :=
  fun x i => Color.paint (Color.flat K) k (f x i)

theorem copy_D (k : K) (f : A → I → X → ℂ) (ψ : Wave X) :
    D (Color.split (Color.flat K) ψ) (copy k f) = D ψ f := by
  have : Nonempty K := ⟨k⟩
  simp only [D,copy,Color.flat_erase,Color.split_norm (Color.flat_valid K X)]

def probe (ψ : Wave X) (f : A → I → X → ℂ) (g : A → J → X → ℂ)
    (T : A → I → J → Module.End ℂ (Wave (K × X))) :=
  ∑ x, ∑ i, ∑ j, (⟪T x i j (Color.split (Color.flat K) ψ),
    Color.split (Color.flat K) (lower (g x j) (lower (f x i) ψ))⟫_ℂ).re

/-- (165) in sum normalization. Only the commutator pays the number of colors.
No fixed-particle or translation-invariance assumption is needed. -/
theorem colored (k : K) (h : Bound T' M) (hc : Separate T' (copy k g))
    (ψ : Wave X) (f : A → I → X → ℂ) {a : ℝ} (hg : ∀ x, RowBound (g x) a) :
    (probe ψ f g T')^2 ≤ D ψ f *
      (Fintype.card K * a * square (fun x i j => T' x i j (Color.split (Color.flat K) ψ)) +
        M * D ψ g) := by
  have : Nonempty K := ⟨k⟩
  have he := two_costs h hc (Color.split (Color.flat K) ψ) (copy k f)
    (a := Fintype.card K*a) (fun x => row_color (hg x) k)
  rw [copy_D,copy_D] at he
  simpa only [probe,B,copy,Color.flat_erase] using he

theorem colored_bound (k : K) (h : Bound T' M) (hc : Separate T' (copy k g))
    {ψ : Wave X} (hu : ‖ψ‖ = 1) (f : A → I → X → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, RowBound (g x) a) :
    (probe ψ f g T')^2 ≤ D ψ f * (Fintype.card K * a * (Fintype.card A * M) + M * D ψ g) := by
  have : Nonempty K := ⟨k⟩
  exact (colored k h hc ψ f hg).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (square_le h
      ((Color.split_norm (Color.flat_valid K X) ψ).trans hu)) (by positivity)) le_rfl) (D_nonneg ψ f))

end Color

end Dual
end Moat
