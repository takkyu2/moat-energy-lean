module

public import Moat.AxialEnds

/-! # Duality between translating the frequency mask and averaging in space
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

def weightFn (Z : Finset (Site L)) (k : Site L) :=
  (√(normSq Z))⁻¹ * Pane.kernel Z k

def window (Z : Finset (Site L)) (x y : Site L) := volume L*‖packet (weightFn Z) x y‖^2

theorem modulation (x i k : Site L) :
    plane k x = phase i x * plane (k-i) x := by
  have he : phase k x = phase i x * phase (k-i) x := by
    rw [phase_comm k,phase_comm i,phase_comm (k-i),←phase_add,add_sub_cancel]
  rw [plane,he,plane,mul_div_assoc]

theorem translate (Z : Finset (Site L)) (i x y : Site L) :
    packet (entry Z i) x y =
      phase i x * conj (phase i y) * packet (weightFn Z) x y := by
  unfold packet
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => ?_
  rw [Equiv.subRight_apply,modulation x i k,modulation y i k,map_mul]
  change (weightFn Z (k-i):ℂ) * _ * _ = _
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem scan (Z : Finset (Site L)) (x i : Site L) (v : Site L → E) :
    (∑ y, packet (entry Z i) x y • v y) =
      ((L:ℂ)*phase i x) • fourier (fun y => packet (weightFn Z) x y • v y) i := by
  rw [fourier,smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [translate,plane,map_div₀,map_natCast,smul_smul,smul_smul]
  congr 1
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem localized (Z : Finset (Site L)) (x : Site L) (v : Site L → E) :
    ∑ i, ‖∑ y, packet (entry Z i) x y • v y‖^2 =
      ∑ y, window Z x y * ‖v y‖^2 := by
  simp only [scan,norm_smul,norm_mul,Complex.norm_natCast,phase_norm,mul_one,mul_pow,
    ←mul_sum,parseval,window,volume]
  simp only [←mul_sum,mul_assoc]

theorem row (h : Frame r Z) (x : Site L) :
    ∑ y, window Z x y = 1 := by
  have he := localized Z x (plane 0)
  simp only [smul_eq_mul,Screen.packet_plane,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,plane_norm,←sum_mul,exact_sum h,one_mul] at he
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  exact mul_right_cancel₀ (by positivity : ((L:ℝ)⁻¹)^2 ≠ 0) (he.symm.trans (one_mul _).symm)

theorem kernel (h : Frame r Z) : Valve.Kernel (window Z) := by
  refine ⟨fun _ _ => mul_nonneg (volume_pos L).le (sq_nonneg _),row h,fun x y => ?_⟩
  rw [window,window,←Sieve.swap _ x y,Complex.norm_conj]

end Axial
end Moat
