module

public import Moat.SaffronProduct
public import Moat.TrayRange
public import Moat.TrayRun

/-! # Short paths and smoothing a single leg of a multi-leg symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Saffron

open Moat.Tray (Sq Ball Quadratic sq_quad ball_quad sq_add allowance allowance_pos)
variable {X : Type} [AddCommGroup X] {Dir : X → Prop}
    {I J : Type} [Fintype I] [Fintype J] {x y z u v : X} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : X → E} {R : X → F} {P : E → Prop} {Q : F → Prop}
    {f g : X → ℝ} {M : X → I → ℝ}

open Moat.Chords Moat.Atlas
open Moat.Skein (Short Ax short_phase)
open Moat.Tray (short_move)
variable {L : ℕ} [NeZero L] {ρ χ : X → Site L} {p q k : Site L}
    {Z : Finset (Site L)} {w : ℝ} {m : ℕ} {W : Site L → I → ℝ}

def Path (Dir : X → Prop) (ρ : X → Site L) :=
  (∀ w v, ρ (w-v) = ρ w - ρ v) ∧ ∀ v, Dir v → Short (ρ v)

theorem spread (hp : Path Dir ρ) (hy : Reach Dir n x y) :
    gap (ρ x) (ρ y) ≤ 4*n*step L := by
  induction n generalizing x with
  | zero => rw [show y = x from hy,gap_zero];simp
  | succ n ih =>
    push_cast
    rcases hy with hy|⟨u,hu,hy⟩
    · linarith only [ih hy,step_pos L]
    have hg : gap (ρ x) (ρ (x-u)) ≤ 4*step L := by rw [hp.1];exact short_move (hp.2 u hu) _
    linarith only [ih hy,hg,gap_tri (ρ x) (ρ (x-u)) (ρ y)]

theorem shell_move (hp : Path Dir ρ) (hy : Reach Dir n x y) :
    height (ρ x) ≤ height (ρ y)+4*n*step L ∧
      height (ρ y) ≤ height (ρ x)+4*n*step L := by
  have hh := spread hp hy
  exact ⟨(change_g ..).trans (add_le_add le_rfl hh),(change_g ..).trans
    (add_le_add le_rfl ((gap_comm ..).trans_le hh))⟩


open Moat.Tray (run level roll rise_run keep small_edge part_pos)
open Moat.Tray (rise)
theorem regular_run (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    (h : ∀ k, Ball B (W k)) (hp : Path Dir ρ) (n : ℕ) (x : X) :
    At Dir d (Ball B) n (fun y => run (Cloud.part L w) W n (ρ y)) x := by
  induction n generalizing W x with
  | zero => exact h (ρ x)
  | succ n ih =>
    rw [roll]
    have hk := ih (keep h (part_pos hw hw'))
    refine ⟨hk x,fun u hu => ⟨hk _,?_⟩⟩
    have he : ∀ Y : Site L → I → ℝ, shift d u (fun y => Y (ρ y)) =
        fun y => rise d (ρ u) Y (ρ y) := by
      intro Y
      funext y i
      simp only [shift,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,rise,hp.1]
    rw [he,rise_run]
    exact ih (small_edge hw hw' hd hh h (hp.2 u hu)) x

theorem regular_level (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    {f : Site L → ℝ} (h : ∀ k, (f k)^2 ≤ B) (hp : Path Dir ρ) (n : ℕ) (x : X) :
    At Dir d (Sq B) n (fun y => level (Cloud.part L w) f n (ρ y)) x := by
  have hb : ∀ k, Ball B (fun _ : Unit => f k) := by intro k;simpa [Ball] using h k
  exact (regular_run hw hw' hd hh (W:=fun v (_ : Unit) => f v) hb hp n x).map
    (fun v => v ()) (fun _ _ => rfl) (fun v hv => by simpa [Ball,Sq] using hv)

end Saffron
end Moat
