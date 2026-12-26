module

public import Moat.ScatterPair

/-! # Reduction of all momentum inputs to two weighted bands
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Scatter
open Moat.Atlas Moat.Weave
variable {B : ℕ} [NeZero B] {p k : Site B} {i j : ZMod B}
    {r K δ C ε U h D x y a b u : ℝ}

variable {L t w I M m : ℝ} {f b₀ : Site B → ℝ}

def normBound (δ w I t : ℝ) := t^4 * ceiling δ / (w*I)

def volumeBound (δ h w I M t : ℝ) :=
  sizeBound t (normBound δ w I t) M (4/h^2)

def localBound (δ h w I M t : ℝ) :=
  normBound δ w I t + volumeBound δ h w I M t / 2

def pairBound (δ h w I M t : ℝ) :=
  24*M*t^6 + 2*t^2*volumeBound δ h w I M t

def energyBound (C a b w I M t : ℝ) :=
  t^4 * (b*w^2)/(w*I) + (1+1/a)*(6*(M*(t^6*(4*(6+(2+C)^2)))))

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

theorem low_sum (hK : r*π ≤ ∫ z in Atlas.cut K, profile z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L)
    (ha : 0 < a) (hw : 0 < w) (hc : 1 ≤ b) (ht : (1+a)*t^2/(r^4*L) ≤ b*w^2)
    (ho : 0 < I) (hv : volume B * (w*I) ≤ ∑ p : Site B, weight δ U w p) :
    volume B * (∑ p, unitCost (Duet.tip B) a t (prob C U h D) p *
      scaled t (weight δ U w) p ^ 2) ≤ t^4 * (b*w^2) / (w*I) :=
  scaled_estimate (positive δ U w) (fun _ hp => s.calibrated hK hL hl ha hw hc ht hp)
    (mul_nonneg (zero_le_one.trans hc) (sq_nonneg _)) (mul_pos hw ho) hv t

theorem correction (hK : r*π ≤ ∫ z in Atlas.cut K, profile z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L) (ht : 0 ≤ t)
    (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2) (hf' : ∀ p, f p ≠ 0 → Low δ U p)
    (hb : ∀ p, 0 ≤ b₀ p) (hb' : ∑ p, b₀ p = 1) (hm : ∀ p, b₀ p ≤ M/volume B)
    (hh : ∀ p, b₀ p ≠ 0 → |Duet.band p| ≤ h)
    (ha : 0 < a) :
    Duet.expense (Duet.tip B) f (Weave.kernel (Duet.tip B) t b₀ f (prob C U h D)) ≤
    volume B * (∑ p, unitCost (Duet.tip B) a t (prob C U h D) p * f p ^ 2) +
      (1+1/a)*(6*(M*(t^6*(4*(6+(2+C)^2))))) := by
  have he := expense_bound ht hf hs hb hb' hm (w := height C)
    (fun k => by unfold height;positivity) (s.column_bound hh)
    (fun p hp => s.height_moment (s.room hK (hf' p hp) hL hl)) (s.separated hf') ha
  rwa [mul_div_cancel₀ _ (volume_pos B).ne'] at he

theorem small_size (hK : r*π ≤ ∫ z in Atlas.cut K, profile z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L) (ht : 0 ≤ t)
    (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2) (hf' : ∀ p, f p ≠ 0 → Low δ U p)
    (hb : ∀ p, 0 ≤ b₀ p) (hb' : ∑ p, b₀ p = 1) (hm : ∀ p, b₀ p ≤ M/volume B)
    (hp : Duet.first f ≤ normBound δ w I t) :
    Duet.second (Weave.kernel (Duet.tip B) t b₀ f (prob C U h D)) ≤
    volumeBound δ h w I M t := by
  have he := size_bound (Duet.tip B) ht hf hs hb hb' hm hp
    (by positivity : 0 ≤ 4/h^2) (fun p hh => s.mass (s.room hK (hf' p hh) hL hl))
  rw [mul_div_cancel₀ _ (volume_pos B).ne'] at he
  exact he

theorem small_contact (hK : r*π ≤ ∫ z in Atlas.cut K, profile z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L) (ht : 0 ≤ t)
    (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2) (hf' : ∀ p, f p ≠ 0 → Low δ U p)
    (hb : ∀ p, 0 ≤ b₀ p) (hb' : ∑ p, b₀ p = 1) (hm : ∀ p, b₀ p ≤ M/volume B)
    (hp : Duet.second (Weave.kernel (Duet.tip B) t b₀ f (prob C U h D)) ≤
      volumeBound δ h w I M t)
    (hu : ∀ i, (∑ j, f (i,j)) ≤ m*t^2) (hn : 0 ≤ m)
    (hc : m*(10/(B*h)) ≤ M/volume B) :
    Duet.strain t f (Weave.kernel (Duet.tip B) t b₀ f (prob C U h D)) ≤
      pairBound δ h w I M t := by
  have hz (p) (hh : f p ≠ 0) := s.room hK (hf' p hh) hL hl
  have he := strain_bound ht hf hs hb hb' hm (prob_nonneg C U h D)
    (fun p h => prob_sum ((volume_pos B).trans_le (hz p h)))
    (s.residual_row ht hf hu hn hz hc) hp
  rw [mul_div_cancel₀ _ (volume_pos B).ne'] at he
  exact he

end Range
end Scatter
end Moat
