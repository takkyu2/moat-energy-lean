module

public import Moat.BalsaSpin
public import Moat.OffsetExchange

/-! # The increment of the dispersion under an axial translation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cove
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ribbon Moat.Tiles
open Moat.Fiber Moat.Offset Moat.Drift
variable {L : ℕ} [NeZero L] {v P ζ j k l : Site L} {o i : Bool}
    {x p w n e r t a b ε θ H α B σ : ℝ}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑺" => Duet.tip L
local notation "𝒖" => other v j
local notation "𝑮" => PairLog.sumSq (other v j) (ζ+j) v
set_option exponentiation.threshold 5000

theorem increment (a b t : ZMod L) :
    |(c (a+t)-c (b+t))-(c a-c b)| ≤ stepDist a b*stepDist t 0 := by
  have ht : stepDist t 0 = |c t-1|+|Chords.s t| := by simp [stepDist,c,Chords.s,angle]
  rw [c_sum,c_sum,show ∀ a b c d e f : ℝ, (a*e-b*f-(c*e-d*f))-(a-c) =
    (a-c)*(e-1)-(b-d)*f from fun _ _ _ _ _ _ => by ring,ht,stepDist]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_nonneg (abs_nonneg (c a-c b)) (abs_nonneg (Chords.s t)),
    mul_nonneg (abs_nonneg (Chords.s a-Chords.s b)) (abs_nonneg (c t-1))]

theorem translate (k l j : Site L) :
    height (k+j) ≤ height (l+j) + height k + height l + gap k l*gap j 0 := by
  have h₁ := increment k.1 l.1 j.1
  have h₂ := increment k.2 l.2 j.2
  have ht : |Duet.band (k+j)-Duet.band (l+j)-(Duet.band k-Duet.band l)| ≤ gap k l*gap j 0 := by
    unfold gap
    change |(c (k.1+j.1)+c (k.2+j.2)-1)-(c (l.1+j.1)+c (l.2+j.2)-1)-
      ((c k.1+c k.2-1)-(c l.1+c l.2-1))| ≤
      (stepDist k.1 l.1+stepDist k.2 l.2)*(stepDist j.1 0+stepDist j.2 0)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,
      mul_nonneg (step_nonneg k.1 l.1) (step_nonneg j.2 0),
      mul_nonneg (step_nonneg k.2 l.2) (step_nonneg j.1 0)]
  change |Duet.band (k+j)| ≤ |Duet.band (l+j)| + |Duet.band k| + |Duet.band l| + _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,le_abs_self (Duet.band (l+j)),
    neg_le_abs (Duet.band (l+j)),le_abs_self (Duet.band k),neg_le_abs (Duet.band k),
    le_abs_self (Duet.band l),neg_le_abs (Duet.band l)]

theorem close (hL : 4 ∣ L) (h : ‖land ζ-LZ.Q‖ ≤ x^350) :
    gap 𝑺 ζ ≤ 4*x^350 := by
  have he := Tiles.tip hL
  have hv := actual_rep ζ
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have h₁ := (max_le_iff.mp h).1
  have h₂ := (max_le_iff.mp h).2
  rw [gap_comm,gap,stepDist,stepDist,←he.1.1,←he.2.1,←he.1.2,←he.2.2,
    ←hv.1.1,←hv.2.1,←hv.1.2,←hv.2.2]
  rw [Prod.fst_sub] at h₁
  rw [Prod.snd_sub] at h₂
  linarith only [h₁,h₂,abs_cos_sub_cos_le (land ζ).1 LZ.Q.1,
    abs_cos_sub_cos_le (land ζ).2 LZ.Q.2,abs_sin_sub_sin_le (land ζ).1 LZ.Q.1,
    abs_sin_sub_sin_le (land ζ).2 LZ.Q.2]

end Cove
end Moat
