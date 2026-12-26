module

public import Moat.ValveTrace
public import Moat.GuardScale

/-! # Operator Jensen inequalities for overlapping finite windows
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

def window (P : I → ℝ) (F : I → X → ℂ) (i : I) := scale (√(P i)) (F i)

theorem window_mass {P : I → ℝ} (hp : ∀ i, 0 ≤ P i) (F : I → X → ℂ) (v : Wave X) :
    localMass (window P F) v = ∑ i, P i * ‖lower (F i) v‖^2 := by
  simp only [localMass,window,lower_scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_sqrt (hp _)]

theorem window_trace {P : I → ℝ} (hp : ∀ i, 0 ≤ P i) (F : I → X → ℂ) :
    trace (window P F) = ∑ i, P i * weight (F i) := by
  simp only [trace,window,weight_scale,sq_sqrt (hp _)]

theorem window_pull {P : I → ℝ} (hp : ∀ i, 0 ≤ P i) (F : I → X → ℂ) (ha : 0 < a)
    (v : Wave X) : pull (window P F) ha v =
      ∑ i, P i * response (window P F) ha (lower (F i) v) := by
  unfold pull
  apply sum_congr rfl
  intro i _
  rw [window,lower_scale,response_smul,sq_sqrt (hp _)]

theorem compare (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hh : ∀ v, t*charge G b v ≤ charge F a v) (v : Wave X) :
    t * response F ha v ≤ response G hb v := by
  have he := optimum G hb v ((t:ℂ) • resolve F ha v)
  have hs (w : Wave X) : charge G b ((t:ℂ) • w) = t^2*charge G b w := by
    have hi : localMass G ((t:ℂ) • w) = t^2*localMass G w := by
      simp only [localMass,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        mul_pow,sq_abs,mul_sum]
    rw [charge,charge,hi,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [hs,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left (hh (resolve F ha v)) ht,
    congrArg (t * ·) (optimum_eq F ha v)]

theorem jensen {P : J → ℝ} (hp : ∀ j, 0 ≤ P j) (hs : ∑ j, P j = 1)
    (F : I → X → ℂ) (G : J → H → X → ℂ) (ha : 0 < a)
    (hm : ∀ v, localMass F v = ∑ j, P j*localMass (G j) v) (v : Wave X) :
    response F ha v ≤ ∑ j, P j*response (G j) ha v := by
  let w := resolve F ha v
  refine le_trans ?_ (sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (optimum (G j) ha v w) (hp j))
  simp only [charge,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,hs,one_mul,← hm]
  exact (optimum_eq F ha v).symm.le

def square (P : I → I → ℝ) (x y : I) := ∑ z, P x z * P z y

structure Kernel (P : I → I → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  sym : ∀ i j, P i j = P j i

theorem Kernel.squared {P : I → I → ℝ} (h : Kernel P) : Kernel (square P) := by
  refine ⟨fun i j => sum_nonneg fun z _ => mul_nonneg (h.pos i z) (h.pos z j),?_,?_⟩
  · intro i
    unfold square
    rw [sum_comm]
    simp_rw [← mul_sum,h.row,mul_one,h.row]
  · intro i j
    exact sum_congr rfl fun z _ => by rw [h.sym z j,h.sym i z,mul_comm]

theorem Kernel.column {P : I → I → ℝ} (h : Kernel P) (i : I) :
    ∑ j, P j i = 1 := by simpa only [h.sym i] using h.row i

end Valve
end Moat
