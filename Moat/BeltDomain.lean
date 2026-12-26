module

public import Moat.Belt
public import Moat.CloudSquare

/-! # Uniform scale and cardinality estimates for the smoothing square
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Belt
open Moat.Chords Moat.Ascent Moat.Trio
variable {L N : ℕ} [NeZero L] {i j : Fin N} {k q : Site L}
    {x z ε δ β R b C : ℝ}


variable {a η : ℝ}

def patch (L : ℕ) [NeZero L] (a x z : ℝ) := Cloud.part L (a*x^2*z^2)

theorem tools (he : 0 < ε) (hC : 0 < C) (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
      (count ε z : ℝ) ≤ C*z^5 ∧ Ascent.inner x z ≤ 1/20 ∧
      ∀ L [NeZero L], 0 < ((patch L a x z).card:ℝ) ∧
      volume L / (patch L a x z).card ≤ C*z^12/x^4 ∧
      ∀ v ∈ patch L a x z, gap v 0 ≤ Ascent.inner x z ∧ gap v 0 ≤ η*Ascent.inner x z := by
  filter_upwards [eventually_price (a:=1/log (1+ε)+1) hC,
    eventually_price (a:=1) (by norm_num : 0 < (1:ℝ)/20),
    eventually_price (a:=a) zero_lt_one,eventually_price (a:=a) hη,
    eventually_price (a:=1024) (by positivity : 0 < C*a^2)] with z hn hd hh hs hb x s
  have hx := s.pos
  have hz := s.zpos
  have ht : Ascent.inner x z ≤ 1/20 := by
    simpa only [Ascent.inner,one_mul] using s.gain₂ zero_le_one hd (by decide : 22 < 100)
  have hle (q : ℝ) (hq : 0 < q) (hl : a ≤ q*z) :
      a*x^2*z^2 ≤ q*Ascent.inner x z := by
    have he := hl.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ s.one (by decide : 20 ≠ 0)) hq.le)
    rw [Ascent.inner]
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^2*z^2)]
  have h₁ : a*x^2*z^2 ≤ Ascent.inner x z := by simpa using hle 1 zero_lt_one hh
  refine ⟨(steps he s.one).trans ?_,ht,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ z^4)]
  intro L inst
  have hv := volume_pos L
  obtain ⟨hp,hv'⟩ := Cloud.part_bound (L:=L)
    (by positivity : 0 < a*x^2*z^2) (h₁.trans ht)
  have hc : 0 < ((patch L a x z).card:ℝ) := lt_of_lt_of_le (by positivity) hp
  refine ⟨hc,?_,fun v h => ⟨(mem_filter.mp (hv' h)).2.trans h₁,
    (mem_filter.mp (hv' h)).2.trans (hle η hη hs)⟩⟩
  refine (div_le_div_of_nonneg_left hv.le (by positivity) hp).trans ?_
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ s.one
    (by decide : 16 ≠ 0)) (by positivity))
  field_simp
  linarith only [h₂]

end Belt
end Moat
