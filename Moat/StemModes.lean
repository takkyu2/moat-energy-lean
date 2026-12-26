module

public import Moat.SkeinBill
public import Moat.SkeinKinetic
public import Moat.SieveFirst

/-! # The direct kinetic source as a symbol on the padded momentum grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Stem

open Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q p z : Site L} {r t w a b e δ σ α d B D : ℝ}
  {H : J → Site L → ℝ} {V : J → Mirror.Test I L} {T : Skein.Input L J E}
  {χ f μ : Site L → ℝ} {ψ : Wave (Site L)}
local notation "𝑉" => volume L

def mean (μ : Site L → ℝ) (H : J → Site L → ℝ) (j : J) (k : Site L) :=
  ∑ t, μ t * H j (k+t)

def input (r : ℝ) (V : J → Mirror.Test I L) (ψ : Wave (Site L)) :=
  fun y j => V j y (record I r ψ)

def blend (H : J → Site L → ℝ) (T : Skein.Input L J E) (k y : Site L) :=
  ∑ i, (H i k:ℂ) • T y i

def front (χ f : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) (k q : Site L) :=
  ((χ (k+q)*f k*f q/L:ℝ):ℂ) • fourier (blend H T k) (k+q)

def table (χ f : Site L → ℝ) (H : J → Site L → ℝ) : Skein.Symbol L J :=
  fun w j => conj (plane w.2.2 0) *
    ((χ w.1*f (Skein.first w)*f w.2.1/L:ℝ):ℂ)*(H j (Skein.first w):ℂ)

theorem blended (H : J → Site L → ℝ) (T : Skein.Input L J E) (k p : Site L) :
    fourier (blend H T k) p = ∑ i, (H i k:ℂ) • fourier (fun y => T y i) p := by
  simp only [fourier,blend,smul_sum,smul_smul,mul_comm (conj _)]
  exact sum_comm

theorem built (χ f : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) :
    Skein.build (table χ f H) T = Skein.pad (front χ f H T) := by
  funext w
  simp only [Skein.build,table,Skein.pad,Skein.first,front,sub_add_cancel,blended,
    smul_sum,smul_smul,mul_assoc]

theorem off {S : Finset (Site L)} (h : ∀ p, f p ≠ 0 → p ∉ S)
    (χ : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E)
    (k p : Site L) (hk : front χ f H T k p ≠ 0) : p ∉ S :=
  h _ fun hp => hk (by simp [front,hp])

theorem norm (χ f : Site L → ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E)
    (k p : Site L) :
    ‖front χ f H T k p‖^2 =
      ((χ (k+p))^2 * (f k)^2 * (f p)^2 /𝑉) * ‖fourier (blend H T k) (k+p)‖^2 := by
  rw [front,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,mul_pow,volume]

end Stem
end Moat
