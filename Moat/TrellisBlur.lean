module

public import Moat.PatchTrim
public import Moat.VaneBack

/-! # The repeated total-momentum blur as a one-step change
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J} {u τ T K ρ : ℝ} {j m n : ℕ}


open Moat.Patchwork

def placed (α C u : ℝ) (F : Site L → Site L → J → ℝ) (n : ℕ) :=
  Lens.raw (Tray.run (part L u) (lift α C F) n)

theorem step_eq (Z : Finset (Site L)) (U : Site L → J → ℝ) (n : ℕ) :
    Lens.raw (Tray.run Z U (n+1)) = smear Z (Lens.raw (Tray.run Z U n)) := by
  funext l i k q
  change Spectral.lifted Z (fun p => Tray.run Z U n p i) k q = _
  rw [Spectral.lifted_smooth]
  rfl

theorem one_step (α C u : ℝ) (F : Site L → Site L → J → ℝ) (n : ℕ) :
    placed α C u F (n+1) - target α C u F =
    smear (part L u) (Lens.raw (Tray.run (part L u) (lift α C F) n - lift α C F)) := by
  rw [placed,step_eq,target,←smear_sub]
  rfl

theorem square (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hD : Patchwork.weight α C B ≤ D^2)
    (hz : 0 < (Z.card:ℝ)) (hZ : ∀ z ∈ Z, gap z 0 ≤ u) (n : ℕ) (p : Site L) :
    ∑ i, ((Tray.run Z (lift α C F) n - lift α C F) p i)^2 ≤ (D*(4*n*u))^2 := by
  rw [show (Tray.run Z (lift α C F) n - lift α C F) p =
      Tray.run Z (fun q i => lift α C F q i - lift α C F p i) n p by
    funext i
    simp only [Pi.sub_apply,Tray.expand,mul_sub,sum_sub_distrib,←sum_mul,Tray.probability hz,one_mul]]
  refine Vane.run_sq hz hZ (fun l hl => (hw.increment hs l p).trans ?_)
  rw [mul_pow D]
  exact mul_le_mul hD (pow_le_pow_left₀ (gap_nonneg ..) hl 2) (sq_nonneg _) (sq_nonneg _)

theorem visible (hw : Data α η A C d F) (hZ : ∀ z ∈ Z, gap z 0 ≤ u)
    (ht : 0 ≤ t) (h : 4*n*u ≤ 2*t) (hr : radius (p-q) q ≤ 4*t)
    (hi : (Tray.run Z (lift α C F) n - lift α C F) p i ≠ 0) : Origin α (8*t) p := by
  by_cases hh : lift α C F p = 0
  · have hm : Tray.run Z (lift α C F) n p i ≠ 0 := by
      simpa only [Pi.sub_apply,hh,Pi.zero_apply,sub_zero] using hi
    obtain ⟨l,hl,he⟩ := Vane.reached hZ hm
    exact origin_shift hw (P:=l) (fun hn => he (congrFun hn i))
      (by rw [gap_comm];exact hl.trans h) hr
  exact origin_shift hw hh (by rw [gap_zero];positivity) hr

end Trellis
end Moat
