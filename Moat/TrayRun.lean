module

public import Moat.TrayAverage

/-! # A single uniform vector bound controls every normalized difference of the smoothed symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

variable {w : ℝ} {m : ℕ} {Z : Finset (Site L)} {v k : Site L}
    {W : Site L → I → ℝ} {ρ : Index L → Site L}

theorem regular_run (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    (h : ∀ k, Ball B (W k)) (hp : Path ρ) (n : ℕ) (x : Index L) :
    At d (Ball B) n (fun y => run (Cloud.part L w) W n (ρ y)) x := by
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

def level (Z : Finset (Site L)) (f : Site L → ℝ) (n : ℕ) (k : Site L) :=
  run Z (fun v (_ : Unit) => f v) n k ()

theorem regular_level (hw : 0 < w) (hw' : w ≤ 1) (hd : 0 < d) (hh : 64 ≤ d*(w*L))
    {f : Site L → ℝ} (h : ∀ k, (f k)^2 ≤ B) (hp : Path ρ) (n : ℕ) (x : Index L) :
    At d (Sq B) n (fun y => level (Cloud.part L w) f n (ρ y)) x := by
  have hb : ∀ k, Ball B (fun _ : Unit => f k) := by intro k;simpa [Ball] using h k
  exact (regular_run hw hw' hd hh (W:=fun v (_ : Unit) => f v) hb hp n x).map
    (fun v => v ()) (fun _ _ => rfl) (fun v hv => by simpa [Ball,Sq] using hv)

theorem level_succ (Z : Finset (Site L)) (f : Site L → ℝ) (n : ℕ) (k : Site L) :
    level Z f (n+1) k = (∑ z ∈ Z, level Z f n (k+z))/Z.card := rfl

theorem level_same {f : Site L → ℝ} (hz : 0 < (Z.card:ℝ)) (ht : ∀ z ∈ Z, gap z 0 ≤ t)
    (h : ∀ p, gap p k ≤ 2*n*t → f p = a) : level Z f n k = a := by
  induction n generalizing k with
  | zero => exact h k (by simp [gap_zero])
  | succ n ih =>
    rw [level_succ,div_eq_iff hz.ne']
    have he (z : Site L) (hv : z ∈ Z) : level Z f n (k+z) = a := by
      refine ih (fun p hp => h p ?_)
      push_cast
      have hh := gap_shift z 0 k
      rw [zero_add,add_comm z k] at hh
      linarith only [hp,hh,ht z hv,gap_tri p (k+z) k]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_comm]

end Tray
end Moat
