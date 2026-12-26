module

public import Moat.PatchFare

/-! # Bounds for the central cancellation and for moving the averaging set
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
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
variable {X Y' : VectorMask L Unit J}

def source (F : Site L → Site L → J → ℝ) : VectorMask L Unit J :=
  fun _ i k q => F k q i

def target (α C a : ℝ) (F : Site L → Site L → J → ℝ) :=
  smear (part L a) (Lens.raw (lift α C F))

def bound (N : ℕ) (ψ : Wave (Site L)) (h E : ℝ) :=
  (N:ℝ) + kinetic ψ / h^2 ≤ E^2*volume L

theorem bound.mono (hn : bound N ψ h E) (hh : 0 < h) (ha : h ≤ a) :
    (N:ℝ) + kinetic ψ / (2*a)^2 ≤ E^2*volume L :=
  le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (kinetic_nonneg _)
    (by positivity) (pow_le_pow_left₀ hh.le (by linarith) 2))) hn

omit [Fintype J] in
theorem source_sub (α C : ℝ) (F : Site L → Site L → J → ℝ) :
    source F - Lens.raw (lift α C F) = Track.mask (error α C F) := by
  funext u i k q
  simp only [Pi.sub_apply,source,Lens.raw,Track.mask,error,add_sub_cancel_right]

variable (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hp : 0 ≤ D) (hD : weight α C B ≤ D^2)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (hh : 0 < h) (hl : 1 ≤ h*L)
include hw hs hp hD hψ hm hE hn hh hl

theorem central (hC : 0 < C)
    (hf : ∀ p i, Jet.Smooth d (C*d) (fun _ => True) (fun q => F (p-q) q i))
    (ht : h ≤ t) (hd : t ≤ d) (ht' : t ≤ 1/20) :
    Side.Charged (bundle ψ M (smear (part L t) (source F) - target α C t F))
      ψ (shell L t) (gain α * (10^6 * D * t) * fare t t E * √(volume L)) := by
  rw [target,←smear_sub,source_sub]
  have ht₀ := hh.trans_le ht
  have htL := hl.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  intro S R hS hR
  refine cost_le hw.transverse ht₀ ht' le_rfl htL hE (hn.mono hh ht)
    hψ hm hS hR (fun _ _ _ => detect hw ht₀.le) (by positivity) ?_
  intro H hg p q hr c hc x y
  exact (control hw hC hs hg ht₀ hd hr hc (hf p) x y).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 10^12))
      (sq_nonneg _)).trans_eq (by ring))

theorem changing (ha : h ≤ a) (ha' : a ≤ 1/20) (hat : a ≤ t)
    (hb : 0 < b) (hb' : b ≤ 1/20) (hbt : b ≤ t) :
    Side.Charged (bundle ψ M (smear (part L a) (Lens.raw (lift α C F) - target α C b F)))
      ψ (shell L t) (gain α * (D * (2*b)) * fare t a E * √(volume L)) := by
  rw [target,change_eq (part_pos L hb hb')]
  have ha₀ := hh.trans_le ha
  have haL := hl.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  intro S R hS hR
  refine cost_le (W:=fun p _ => change (part L b) (lift α C F) p)
    hw.transverse ha₀ ha' hat haL hE (hn.mono hh ha) hψ hm hS hR
    (fun _ _ _ hr => detect_shift hw (hb.trans_le hbt).le hr
      (fun _ hz => (support_bound hb hb' _ hz).trans hbt)) (by positivity) ?_
  intro H hg p q hr c hc
  refine Track.fixed _ _ _ _ (sq_nonneg _) ((change_bound hw hs
    (part_pos L hb hb') (support_bound hb hb') p).trans ?_)
  rw [mul_pow D]
  exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)

end Patchwork
end Moat
