module

public import Moat.SaffronPath
public import Moat.TrayPhase

/-! # Dispersion differences along an arbitrary short path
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
    {M : X → I → ℝ}

open Moat.Chords Moat.Atlas
open Moat.Skein (Short Ax short_phase)
open Moat.Tray (short_move)
variable {L : ℕ} [NeZero L] {ρ χ : X → Site L} {p q k : Site L}
    {Z : Finset (Site L)} {w : ℝ} {m : ℕ} {W : Site L → I → ℝ}

variable {f₀ : X → ℂ}
def UnitStep (Dir : X → Prop) (d : ℝ) (f : X → ℂ) :=
  (∀ w, ‖f w‖ = 1) ∧ ∀ v, Dir v → ∃ c : ℂ, ‖c‖ ≤ 1 ∧
    ∀ w, ((1/d:ℝ):ℂ)*(f w-f (w-v)) = f w*c

theorem path_step (hd : 0 < d) (hl : step L ≤ d) {ρ : X → Site L} (h : Path Dir ρ)
    (hx : Ax p) : UnitStep Dir d (fun w => phase (ρ w) p) := by
  refine ⟨fun w => phase_norm ..,fun v hv => ⟨((1/d:ℝ):ℂ)*(1-phase p (-ρ v)),?_,?_⟩⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/d),
      one_div,inv_mul_le_iff₀ hd,mul_one]
    refine (short_phase hx ?_).trans hl
    have hs := h.2 v hv
    simp only [Short,neg_eq_zero,neg_neg] at *
    tauto
  intro w
  dsimp only
  rw [h.1,phase_comm _ p,phase_comm _ p,sub_eq_add_neg (ρ w),phase_add]
  ring

theorem circle (h : UnitStep Dir d f₀) (x : X) (n : ℕ) :
    At Dir d Tray.unit n f₀ x := by
  induction n generalizing x with
  | zero => exact (h.1 x).le
  | succ n ih =>
    refine ⟨ih _,fun u hu => ⟨ih _,?_⟩⟩
    obtain ⟨c,hc,hf⟩ := h.2 u hu
    have he : shift d u f₀ = fun w => f₀ w*c := by
      funext w;rw [shift,Complex.real_smul];exact hf w
    rw [he]
    refine (ih x).map (·*c) ?_ ?_
    · intro v w; rw [Complex.real_smul,Complex.real_smul,mul_assoc,sub_mul]
    intro v hv
    rw [Tray.unit,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans hv

theorem step_circle (hd : 0 < d) (hs : step L ≤ d) (hp : Path Dir ρ)
    (hv : Ax p) (hu : Dir u) (x : X) (n : ℕ) :
    At Dir d (Sq ((step L/d)^2)) n (shift d u (fun y => (phase (ρ y) p).re)) x := by
  have ht := step_pos L
  obtain ⟨c,hc,hf⟩ := (path_step ht le_rfl hp hv).2 u hu
  have h := circle (path_step hd hs hp hv) x n
  have he : At Dir d (Sq 1) n (fun y => (phase (ρ y) p*c).re) x := by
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

def dispersion (ρ : X → Site L) (x : X) := g (momentum (ρ x))

theorem step_band (hd : 0 < d) (hs : step L ≤ d) (hp : Path Dir ρ)
    (hu : Dir u) (x : X) (n : ℕ) :
    At Dir d (Sq (4*(step L/d)^2)) n (shift d u (dispersion ρ)) x := by
  have h₁ := step_circle hd hs hp (Or.inl rfl) hu x n
  have h₂ := step_circle hd hs hp (Or.inr rfl) hu x n
  refine ((h₁.plus h₂).sq_up (by linarith)).congr ?_
  intro y _
  simp only [shift,smul_eq_mul,dispersion,(phase_step _).1,(phase_step _).2,g,momentum]
  ring

theorem band (hd : 0 < d) (hs : step L ≤ d) (hp : Path Dir ρ)
    (hw : 4*(step L/d)^2 ≤ B) (ht : ∀ y, Reach Dir n x y → height (ρ y)^2 ≤ B) :
    At Dir d (Sq B) n (dispersion ρ) x := by
  induction n generalizing x with
  | zero =>
    simpa only [height,sq_abs,At,Sq,dispersion] using ht x (here ..)
  | succ n ih =>
    exact ⟨ih (fun y hy => ht _ (.inl hy)),fun u hu =>
      ⟨ih (fun y hy => ht _ (.inr ⟨u,hu,hy⟩)),(step_band hd hs hp hu x n).sq_up hw⟩⟩

end Saffron
end Moat
