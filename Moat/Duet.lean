module

public import Moat.MosaicTrial

/-! # A quarter-period carrier and its two Fourier quadratures
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Duet
open Moat.Graft
variable {B : ℕ} [NeZero B] {Q p q x : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {T : Site B → Site B → ℝ}

def band (p : Site B) := g (momentum p)

def tip (B : ℕ) : Site B := (↑(B/4),0)

def Axis (Q : Site B) := band Q = 0 ∧ -(Q + Q) = Q + Q

theorem add_left (k l x : Site B) : phase (k+l) x = phase k x * phase l x := by
  rw [phase_comm (k+l),phase_add,phase_comm k,phase_comm l]

theorem neg_left (k x : Site B) : phase (-k) x = conj (phase k x) := by
  rw [phase_comm (-k),phase_neg,phase_comm k]

theorem unit (k x : Site B) : phase k x * conj (phase k x) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]

theorem reflect (p : Site B) : band (-p) = band p := by
  have hk (q : Site B) : band q = (phase q (ex B)).re + (phase q (ey B)).re - 1 := by
    rw [(phase_step q).1,(phase_step q).2]; rfl
  rw [hk,hk,neg_left,neg_left,Complex.conj_re,Complex.conj_re]

theorem axis (hB : 4 ∣ B) : Axis (tip B) := by
  have hb : 0 < B := Nat.pos_of_ne_zero (NeZero.ne B)
  have hd := Nat.mul_div_cancel' hB
  constructor
  · have hx : angle ((B/4 : ℕ) : ZMod B) = π/2 := by
      rw [angle,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
      have he : (4:ℝ)*(B/4 : ℕ) = B := by exact_mod_cast hd
      have hp : 0 < (B:ℝ) := by exact_mod_cast hb
      field_simp
      linarith only [he]
    simp [band,tip,momentum,g,hx,show angle (0:ZMod B) = 0 by simp [angle]]
  · apply neg_eq_iff_add_eq_zero.mpr
    have hh : ((4*(B/4) : ℕ) : ZMod B) = 0 := by rw [hd,ZMod.natCast_self]
    push_cast at hh
    ext
    · simp only [tip,Prod.fst_add,Prod.fst_zero]
      linear_combination hh
    · simp [tip]

def coeff : ℂ := (1 - Complex.I)/2

def ray (Q x : Site B) := coeff * phase Q x
def mix (Q x : Site B) (a b : ℝ) := ray Q x * a + conj (ray Q x) * b

theorem coeff_sq : coeff ^ 2 = -Complex.I/2 := by
  unfold coeff
  linear_combination Complex.I_sq/4

theorem ray_sq (h : Axis Q) (x : Site B) : ((ray Q x)^2).re = 0 := by
  have ht : (phase (Q+Q) x).im = 0 := Complex.conj_eq_iff_im.mp (by rw [←neg_left,h.2])
  rw [ray,mul_pow,coeff_sq,sq,←add_left]
  simp [Complex.div_ofNat_re,Complex.div_ofNat_im,ht]

theorem ray_norm (Q x : Site B) : Complex.normSq (ray Q x) = 1/2 := by
  rw [ray,map_mul,Complex.normSq_eq_norm_sq (phase _ _),phase_norm]
  norm_num [coeff,Complex.normSq_apply,Complex.div_ofNat_re,Complex.div_ofNat_im]

theorem mix_norm (h : Axis Q) (x : Site B) (a b : ℝ) :
    ‖mix Q x a b‖^2 = (a^2 + b^2)/2 := by
  have he : (ray Q x * a) * conj (conj (ray Q x) * b) = (ray Q x)^2 * (a*b:ℝ) := by
    rw [map_mul,starRingEnd_self_apply,Complex.conj_ofReal,Complex.ofReal_mul]; ring
  rw [mix,Complex.sq_norm,Complex.normSq_add,he,map_mul,map_mul,Complex.normSq_conj,
    ray_norm,Complex.mul_re,ray_sq h]
  simp only [Complex.ofReal_im,Complex.normSq_ofReal]
  ring

def tone (Q : Site B) (t : ℝ) (x : Site B) := mix Q x t t

theorem tone_norm (h : Axis Q) (ht : 0 ≤ t) (x : Site B) : ‖tone Q t x‖ = t := by
  apply (sq_eq_sq₀ (norm_nonneg _) ht).mp
  rw [tone,mix_norm h]; ring

theorem tone_sq (h : Axis Q) (x : Site B) (t : ℝ) : tone Q t x ^ 2 = (t:ℂ)^2 := by
  have hc : conj (tone Q t x) = tone Q t x := by
    simp [tone,mix,add_comm]
  rw [sq,←show tone Q t x * conj (tone Q t x) = tone Q t x * tone Q t x by rw [hc],
    Complex.mul_conj, Complex.normSq_eq_norm_sq,tone,mix_norm h,←Complex.ofReal_pow]
  congr 1
  ring

theorem pure (p x : Site B) (z : ℂ) :
    stencil (fun x => z * phase p x) x = z * phase p x * band p := by
  simp only [stencil,smul_eq_mul,sub_eq_add_neg,phase_add,phase_neg,band,←phase_symbol]
  ring

theorem tone_zero (h : Axis Q) (t : ℝ) (x : Site B) : stencil (tone Q t) x = 0 := by
  have he : tone Q t = fun y => (coeff*(t:ℂ)) * phase Q y + (conj coeff*(t:ℂ))*phase (-Q) y := by
    funext y
    rw [tone,mix,ray,map_mul,neg_left]
    ring
  rw [he,HC.stencil_add,pure,pure,reflect,h.1]
  simp

end Duet
end Moat
