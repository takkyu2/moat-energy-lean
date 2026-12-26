module

public import Moat.TrayScalar

/-! # Differentiating the band function with a gain on the first difference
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

open Moat.Atlas
variable {ρ : Index L → Site L} {p : Site L} {f : Index L → ℂ}

def unit (z : ℂ) := ‖z‖ ≤ 1

theorem circle (h : UnitStep d f) (x : Index L) (n : ℕ) :
    At d unit n f x := by
  induction n generalizing x with
  | zero => exact (h.1 x).le
  | succ n ih =>
    refine ⟨ih _,fun u hu => ⟨ih _,?_⟩⟩
    obtain ⟨c,hc,hf⟩ := h.2 u hu
    have he : shift d u f = fun w => f w*c := by
      funext w;rw [shift,Complex.real_smul];exact hf w
    rw [he]
    refine (ih x).map (·*c) ?_ ?_
    · intro v w; rw [Complex.real_smul,Complex.real_smul,mul_assoc,sub_mul]
    intro v hv
    rw [unit,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans hv

theorem step_circle (hd : 0 < d) (hs : step L ≤ d) (hp : Path ρ)
    (hv : Ax p) (hu : Step u) (x : Index L) (n : ℕ) :
    At d (Sq ((step L/d)^2)) n (shift d u (fun y => (phase (ρ y) p).re)) x := by
  have ht := step_pos L
  obtain ⟨c,hc,hf⟩ := (path_step ht le_rfl hp hv).2 u hu
  have h := circle (path_step hd hs hp hv) x n
  have he : At d (Sq 1) n (fun y => (phase (ρ y) p*c).re) x := by
    refine h.map (fun z => (z*c).re) ?_ ?_
    · intro v w
      rw [Complex.real_smul,mul_assoc,Complex.re_ofReal_mul,sub_mul,Complex.sub_re,smul_eq_mul]
    intro z hz
    have h₁ := (Complex.abs_re_le_norm (z*c)).trans (by
      rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans hz : ‖z*c‖ ≤ 1)
    simpa only [Sq,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  refine ((he.scale (step L/d)).sq_up (by rw [mul_one])).congr ?_
  intro y _
  rw [←hf,Complex.re_ofReal_mul,Complex.sub_re,shift,smul_eq_mul]
  field_simp

def dispersion (ρ : Index L → Site L) (x : Index L) := g (momentum (ρ x))

theorem step_band (hd : 0 < d) (hs : step L ≤ d) (hp : Path ρ)
    (hu : Step u) (x : Index L) (n : ℕ) :
    At d (Sq (4*(step L/d)^2)) n (shift d u (dispersion ρ)) x := by
  have h₁ := step_circle hd hs hp (Or.inl rfl) hu x n
  have h₂ := step_circle hd hs hp (Or.inr rfl) hu x n
  refine ((h₁.plus h₂).sq_up (by linarith)).congr ?_
  intro y _
  simp only [shift,smul_eq_mul,dispersion,(phase_step _).1,(phase_step _).2,g,momentum]
  ring

theorem band (hd : 0 < d) (hs : step L ≤ d) (hp : Path ρ)
    (hw : 4*(step L/d)^2 ≤ B) (ht : ∀ y, Reach n x y → height (ρ y)^2 ≤ B) :
    At d (Sq B) n (dispersion ρ) x := by
  induction n generalizing x with
  | zero =>
    simpa only [height,sq_abs,At,Sq,dispersion] using ht x (here ..)
  | succ n ih =>
    exact ⟨ih (fun y hy => ht _ (.inl hy)),fun u hu =>
      ⟨ih (fun y hy => ht _ (.inr ⟨u,hu,hy⟩)),(step_band hd hs hp hu x n).sq_up hw⟩⟩

end Tray
end Moat
