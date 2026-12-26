module

public import Moat.CoralMean
public import Moat.CoralSpread
public import Moat.HazelPrice

/-! # The pair bias in each total-momentum fiber
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

def coeff (w : ℝ) (H : Bool → Site L → ℝ) (k p : Site L) (i : Bool) :=
  (-w)*H i k - rad w k/rad w p*((-w)*H i p)

def slice (T : Skein.Input L Bool E) (P : Site L) (i : Bool) :=
  fourier (fun y => T y i) P

def toll (w : ℝ) (H : Bool → Site L → ℝ) (T : Skein.Input L Bool E)
    (k p : Site L) :=
  ‖Hazel.bias (𝒈 k) (𝒈 p) (Hazel.raw H T k p) (Hazel.raw H T p k)‖^2/
    Hazel.den w (𝒈 k) (𝒈 p)

theorem toll_nonneg (hw : 0 < w) (H : Bool → Site L → ℝ) (T : Skein.Input L Bool E)
    (k p : Site L) : 0 ≤ toll w H T k p := by
  unfold toll Hazel.den
  positivity

theorem moved (hw : 0 < w) (hp : 0 < rad w p) (H : Bool → Site L → ℝ)
    (T : Skein.Input L Bool E) (k : Site L) :
    Hazel.bias (𝒈 k) (𝒈 p) (Hazel.raw H T k p) (Hazel.raw H T p k) =
    (rad w p:ℂ) • (∑ i, (coeff w H k p i:ℂ) • slice T (k+p) i) := by
  rw [Hazel.bias,Hazel.raw,Hazel.raw,add_comm p k,Stem.blended,Stem.blended,
    smul_sum,smul_sum,smul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold slice
  rw [smul_smul,smul_smul,smul_smul,←sub_smul,←Complex.ofReal_mul,←Complex.ofReal_mul,
    ←Complex.ofReal_mul,←Complex.ofReal_sub,unscale hw k,unscale hw p]
  congr 2
  unfold coeff
  field_simp

theorem close (z : Zone w η α B) (hm : Clouded μ η w)
    (hk : k ∈ arc P η w) (hP : δ*w ≤ gap P 0) (hd : 0 < δ) (i : Bool) :
    |coeff w (Stem.mean μ (Tariff.low α B w)) k (P-k) i -
      spread (rad w k) (rad w (P-k))| ≤ 1200*η := by
  obtain ⟨ht,hx,_,hp,hu⟩ := range z hk hP
  apply approximation hx (by linarith only [hd,hp])
  · refine mean z hm hx (fun j => ?_) i
    exact (axis z.hη' ht j).trans (le_add_of_nonneg_left <|
      mul_nonneg (mul_nonneg (by norm_num) z.hw.le) (by linarith))
  refine mean z hm (by linarith only [hd,hp,hx]) (fun j => ?_) i
  exact (other z.hη' ht j).trans (by linarith only [hu])

end Coral
end Moat
