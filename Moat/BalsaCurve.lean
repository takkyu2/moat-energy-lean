module

public import Moat.FlaxResult
public import Moat.GaugeRemainder

/-! # Lift any sufficiently thin lattice site to the continuous moat
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balsa
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

theorem repair (h : Small x) (ha : |a| ≤ π) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : |cos a - c| ≤ x^798) : ∃ b, |b| ≤ π ∧ cos b = c ∧ |a-b| ≤ x^396 := by
  obtain ⟨s,hs⟩ := choose_sign a ha
  have ht := arccos_nonneg c
  have hu := arccos_le_pi c
  have he := cos_arccos (by linarith only [hc] : -1 ≤ c) hc'
  refine ⟨Contour.sign s*arccos c,?_,by rw [cos_sign,he],?_⟩
  · rw [abs_mul,abs_sign,one_mul,abs_of_nonneg ht]
    exact hu
  rw [←hs,←mul_sub,abs_mul,abs_sign,one_mul]
  exact signed_recover ⟨arccos_nonneg _,arccos_le_pi _⟩ ⟨ht,hu⟩ h
    (by rw [he,cos_arccos (neg_one_le_cos _) (cos_le_one _)];exact hd)

theorem project (h : Small x) (hk : k ∈ zone) (hg : |g k| ≤ x^798) :
    ∃ q ∈ curve, ‖q-k‖ ≤ x^396 := by
  let c := max 0 (cos k.1)
  have hc : 0 ≤ c := le_max_left ..
  have hc' : c ≤ 1 := max_le zero_le_one (cos_le_one _)
  have hs : |cos k.1-c| ≤ x^798 ∧ |cos k.2-(1-c)| ≤ x^798 := by
    have hz := pow_nonneg h.pos.le 798
    unfold g at hg
    dsimp [c]
    rcases le_total 0 (cos k.1) with hl|hl
    · rw [max_eq_right hl,sub_self,abs_zero]
      exact ⟨hz,by rwa [show cos k.2-(1-cos k.1) = cos k.1+cos k.2-1 by ring]⟩
    rw [max_eq_left hl,sub_zero,sub_zero]
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [hl,abs_le.mp hg,cos_le_one k.2,hz]
  obtain ⟨a,ha,ha',ha₀⟩ := repair h (abs_le.mpr hk.1) hc hc' hs.1
  obtain ⟨b,hb,hb',hb₀⟩ := repair h (abs_le.mpr hk.2) (sub_nonneg.mpr hc')
    (sub_le_self _ hc) hs.2
  refine ⟨(a,b),⟨ha,hb,?_⟩,?_⟩
  · change cos a+cos b-1=0
    rw [ha',hb'];ring
  rw [norm_sub_rev,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le ha₀ hb₀

theorem lift (h : Scale x L α B w) (hv : Fiber.Far α B w v) :
    ∃ q ∈ curve, ‖q-land v‖ ≤ x^396 ∧ |J q-jac false v| ≤ x^396 ∧ x ≤ J q := by
  have he : |g (land v)| ≤ x^798 := by
    rw [(actual_rep v).band]
    exact (hv.2.trans h.extent).trans h.mono
  obtain ⟨q,hq,hd⟩ := project h.toSmall (land_mem _) he
  have hj : |J q-jac false v| ≤ x^396 := by
    change abs (|sin q.2|-|Chords.s v.2|) ≤ _
    rw [←(actual_rep v).2.2]
    rw [Prod.norm_def] at hd
    exact (abs_abs_sub_abs_le ..).trans ((abs_sin_sub_sin_le ..).trans
      (by simpa only [Prod.snd_sub,Real.norm_eq_abs] using (max_le_iff.mp hd).2))
  have hh : x^396 ≤ x := by simpa using h.mono (i:=1) (j:=396)
  exact ⟨q,hq,hd,hj,by linarith only [hh,h.inner,hv.1 false,(abs_le.mp hj).1,h.pos]⟩

end Balsa
end Moat
