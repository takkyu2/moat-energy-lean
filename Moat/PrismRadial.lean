module

public import Moat.PrismMove
public import Moat.ShellEnergy

/-! # Paying for a large radial leg using only energy in an angular band
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Prism
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}
open Moat.Glide
variable {h : ℝ} {n m : ℕ} {D : Finset (Site L)}

variable {K : Square L} {c e : ℝ}


def EnergyLeg (h t : ℝ) (S : Finset (Site L)) :=
  t ≤ h ∨ ∀ k ∈ S, k ∉ shell L (t/4)

def Radial (ψ : Wave (Site L)) (K : Square L) (h t c e : ℝ) :=
  ∀ (S R : Finset (Site L)), S ⊆ shell L t → R ⊆ shell L t → EnergyLeg h t S →
    |rect K S R| ≤ c*t*√(occ ψ S)+e

def Raw (ψ : Wave (Site L)) (K : Square L) (h t c e : ℝ) :=
  ∀ (S R : Finset (Site L)), S ⊆ shell L t → R ⊆ shell L t →
    |rect K S R| ≤ (c+e*√(fund ψ h R))*t*√(occ ψ S)

def Detected (K : Square L) (D : Finset (Site L)) (t : ℝ) :=
  ∀ k ∈ shell L t, ∀ q ∈ shell L t, K k q ≠ 0 → k ∈ D ∨ q ∈ D

theorem EnergyLeg.subset (he : EnergyLeg h t S) (hs : X ⊆ S) : EnergyLeg h t X :=
  he.imp_right fun h₁ k hk => h₁ k (hs hk)

theorem EnergyLeg.bound (he : EnergyLeg h t S) (ψ : Wave (Site L))
    (hh : 0 < h) (ht : 0 < t) (hs : S ⊆ D) :
    t*√(occ ψ S) ≤ 4*h*√(fund ψ h D) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget_mono ψ h hs) (by positivity))
  rcases he with h₁|h₁
  · exact mul_le_mul (by linarith) (budget ψ h S) (sqrt_nonneg _) (by positivity)
  linarith only [tail ψ hh (by positivity : 0 < t/4) h₁]

theorem Radial.increase (hr : Radial ψ K h t c e) (ht : 0 < t) (hc : c ≤ A)
    (he : e ≤ B) : Radial ψ K h t A B :=
  fun S R hs hv hi => (hr S R hs hv hi).trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht.le) (sqrt_nonneg _)) he)

theorem partition (hd : Detected K D t) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    rect K S R = rect K (S ∩ D) R + rect K (S \ D) (R ∩ D) := by
  unfold rect
  rw [←sum_inter_add_sum_sdiff S D]
  refine congrArg (_ + ·) (sum_congr rfl fun k hk => ?_)
  refine (sum_subset inter_subset_left ?_).symm
  intro q hq hn
  have hh := mem_sdiff.mp hk
  by_contra he
  exact hn (mem_inter.mpr ⟨hq,(hd k (hs hh.1) q (hr hq) he).resolve_left hh.2⟩)

theorem Raw.charge (hK : Raw ψ K h t c e) (hh : 0 < h) (ht : 0 < t)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t)
    (hl : EnergyLeg h t S) (hx : S ⊆ X) (hy : R ⊆ Y) (hd : S ⊆ D) :
    |rect K S R| ≤ c*t*√(occ ψ D)+
      4*e*h*(√(fund ψ h X)*√(fund ψ h Y)) := by
  refine (hK S R hs hr).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (occ_mono ψ hd)) (by positivity)) ?_
  rw [mul_assoc _ t]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (budget_mono ψ h hy) he)
    (hl.bound ψ hh ht hx) (by positivity) (by positivity)).trans_eq (by ring)

theorem Raw.radial (hK : Raw ψ K h t c e) (hh : 0 < h) (ht : 0 < t)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hd : Detected K D t) :
    Radial ψ K h t (2*c) (8*e*h*(√(fund ψ h D)*√(fund ψ h univ))) := by
  intro S R hs hr hl
  rw [partition hd hs hr]
  have h₁ := hK.charge hh ht hc he (inter_subset_left.trans hs) hr
    (hl.subset inter_subset_left) (show S ∩ D ⊆ D from inter_subset_right) (subset_univ _) inter_subset_left
  have h₂ := hK.charge hh ht hc he (sdiff_subset.trans hs)
    (inter_subset_left.trans hr) (hl.subset sdiff_subset) (subset_univ _)
    (show R ∩ D ⊆ D from inter_subset_right) (show S \ D ⊆ S from sdiff_subset)
  exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Prism
end Moat
