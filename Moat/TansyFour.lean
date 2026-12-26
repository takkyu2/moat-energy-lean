module

public import Moat.TansyBlend
public import Moat.TansyAngle

/-! # Operators on four oriented terminal profiles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Contour LZ Tiles


open Moat.Balsa
local notation "𝑺" => Duet.tip L
local notation "𝑹" => Balsa.spin L o i
variable {x α B : ℝ}

local notation "𝒇" => displacement X n w φ
local notation "𝒎" => mask X n σ
local notation "𝜂" => (C*(w⁻¹*(12*(2*𝛥))))
set_option exponentiation.threshold 5000

variable {a : ℝ}

open Moat.Skein
variable {A : Bool → Bool → Site L → Site L → (Bool × Axial.Label L) → ℝ}
    {m : Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L (Bool × Axial.Label L) E}
local notation "𝕏" => screen X n σ a


def mergeRows (A : Bool → Bool → Site L → Site L → (Bool × Label L) → ℝ)
    (P q : Site L) (j : Bool × Label L) :=
  (-(1/2):ℝ)*(∑ o, ∑ i, A o i P q j)

def coeff (X Z : Finset (Site L)) (n : ℕ) (w σ a : ℝ) (φ : Momentum → ℝ) (o i : Bool) :=
  Briar.row (displacement X n w φ o i) (screen X n σ a o i) (run X (vector Z o) n)

def added (X Z : Finset (Site L)) (n : ℕ) (w σ a : ℝ) (φ : Momentum → ℝ)
    (T : Skein.Input L (Bool × Label L) E) (P q : Site L) :=
  ((1/2:ℝ):ℂ) • ∑ o, ∑ i, ((displacement X n w φ o i P*screen X n σ a o i q:ℝ):ℂ) •
    view X Z n T o (P+q)

theorem source (X Z : Finset (Site L)) (n : ℕ) (w σ a : ℝ) (φ : Momentum → ℝ)
    (T : Skein.Input L (Bool × Label L) E) :
    Flux.source (mergeRows (coeff X Z n w σ a φ)) T = -added X Z n w σ a φ T := by
  funext P q
  simp only [Pi.neg_apply,added,Flux.source,mergeRows,coeff,Briar.row,view,Fintype.sum_bool,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,neg_mul,neg_smul,add_smul,
    sum_neg_distrib,sum_add_distrib,smul_sum,smul_smul,smul_add,mul_assoc,mul_add]
  abel

omit [NeZero L] in
theorem compiled (σ : ℝ) (m : Site L → Site L → ℝ)
    (A : Bool → Bool → Site L → Site L → (Bool × Label L) → ℝ) :
    Flux.matrix σ m (mergeRows A) =
      fun x j => ((-(1/2:ℝ)):ℂ)*((Flux.matrix σ m (A true true) x j +
        Flux.matrix σ m (A true false) x j) + (Flux.matrix σ m (A false true) x j +
        Flux.matrix σ m (A false false) x j)) := by
  funext x j
  simp only [Flux.matrix,Flux.vertex,Flux.rail,mergeRows,Fintype.sum_bool,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_neg]
  ring

theorem regular_four (h : ∀ o i, Regular d B n (Flux.matrix σ m (A o i))) :
    Regular d (16*B) n (Flux.matrix σ m (mergeRows A)) := by
  rw [compiled]
  have ht := ((h true true).add (h true false)).add ((h false true).add (h false false))
  refine (ht.scale (c:=((-(1/2:ℝ)):ℂ)) ?_).mono (le_of_eq (by ring))
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs]
  norm_num

end Tansy
end Moat
