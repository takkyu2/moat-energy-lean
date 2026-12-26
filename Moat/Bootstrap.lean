module

public import Moat.Field

/-! # Uniform one- and two-annihilation estimates on the actual exponential state
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

abbrev Triple (X : Type) := X → Pair X

def loss (m : X → ℂ) (V : Pair X) (T : Triple X) (ψ : Wave X) (i : X) :=
  create i (put (T i i) ψ + (2*m i) • field V T i ψ + field V T i (field V T i ψ))

variable {V : Pair X} {T : Triple X} {m : X → ℂ} {ψ : Wave X} {H C S J t a s : ℝ}

theorem field_norm (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    {R : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ t) (hm : ∀ i, ‖m i‖ ≤ t)
    (hR : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ R)
    (hsym : ∀ i j k, T i j k = T i k j) (hT : ∀ i, PairBounds m (T i) H C S)
    (i : X) : ‖quad (T i) ψ‖ ≤ H + C + S*(t+3*R) := by
  have hp (j k : X) : ‖ann j (ann k ψ)‖ ≤ t+R := by
    have hi := norm_sub_norm_le (ann k ψ) (m k • ψ)
    rw [norm_smul,hu,mul_one] at hi
    exact (ann_norm (ann_fits hf k) j).trans (by linarith [hR k,hm k])
  exact (quad_le hf hu hr (add_nonneg ht hr) hR hp (hsym i) (hT i)).trans_eq (by ring)

theorem field_op (hs : ∀ i, size (V i) ≤ s) (hT : ∀ i, PairBounds m (T i) H C S)
    (i : X) (φ : Wave X) : ‖field V T i φ‖ ≤ (s+S) * ‖φ‖ := by
  change ‖put (V i) φ + quad (T i) φ‖ ≤ _
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((put_op _ _).trans (mul_le_mul_of_nonneg_right (hs _) (norm_nonneg _)))
    ((quad_op _ _).trans (mul_le_mul_of_nonneg_right (hT i).sum (norm_nonneg _))))

theorem residual {i : X} (he : ann i ψ = m i • ψ + field V T i ψ - loss m V T ψ i) :
    ann i ψ - (m i • ψ + put (V i) ψ) = quad (T i) ψ - loss m V T ψ i := by
  rw [he]
  change m i • ψ + (put (V i) ψ + quad (T i) ψ) - _ - _ = _
  abel

theorem cluster_deviation (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (he : ∀ i, ann i ψ = m i • ψ + field V T i ψ - loss m V T ψ i)
    (hm : ∀ i, ‖m i‖ ≤ t) (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (ha : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s)
    (hsym : ∀ i j k, T i j k = T i k j) (hT : ∀ i, PairBounds m (T i) H C S)
    (hj : ∀ i, size (T i i + (2*m i) • V i) ≤ J)
    (ht' : t ≤ 1/4) (hs' : s+3*S ≤ 1/8) (hc : H+C+S*t ≤ a/4) (hj' : J ≤ a/4) :
    ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4*a := by
  intro i
  let r (i : X) := ‖ann i ψ - m i • ψ‖
  obtain ⟨j,_,hmax⟩ := exists_max_image univ r ⟨i,mem_univ _⟩
  have hR : ∀ k, ‖ann k ψ - m k • ψ‖ ≤ r j := fun k => hmax k (mem_univ _)
  have hr : 0 ≤ r j := norm_nonneg _
  have ha₀ := (rms_nonneg _).trans (ha i)
  have hs₀ := (size_nonneg _).trans (hs i)
  have ht := (norm_nonneg _).trans (hm i)
  have hS := (mass₂_nonneg _).trans (hT i).sum
  have hp := (centered_put hf hu (ho j) hR).trans
    (add_le_add (mul_le_mul_of_nonneg_right (hs j) hr) (ha j))
  have hq := field_norm hf hu hr ht hm hR hsym hT j
  have hw : ‖field V T j ψ‖ ≤ ‖put (V j) ψ‖ + ‖quad (T j) ψ‖ := norm_add_le _ _
  have hl : ‖loss m V T ψ j‖ ≤ J + 2*t*‖quad (T j) ψ‖ + (s+S)*‖field V T j ψ‖ :=
    field_error hu (hm j) (hj j) le_rfl (field_op hs hT j _) j
  have hu₁ : r j ≤ ‖field V T j ψ‖ + ‖loss m V T ψ j‖ := by
    dsimp [r]
    rw [he,show ∀ a b c : Wave X, a+b-c-a=b-c from fun _ _ _ => by abel]
    exact norm_sub_le _ _
  have h2 : r j ≤ 2 * (‖put (V j) ψ‖ + ‖quad (T j) ψ‖) + J := by
    linarith only [hu₁,hl,hw,mul_le_mul_of_nonneg_right ht' (norm_nonneg (quad (T j) ψ)),
      mul_le_mul_of_nonneg_right (show s+S ≤ 1/4 by linarith) (norm_nonneg (field V T j ψ)),
      norm_nonneg (put (V j) ψ),norm_nonneg (quad (T j) ψ)]
  refine (hmax i (mem_univ _)).trans ?_
  linarith only [hp,hq,h2,hc,hj',mul_le_mul_of_nonneg_right hs' hr,ha₀]

def pairCap (t a s S Y J : ℝ) :=
  t*(t+4*a) + (t*(2*a) + s*(4*a) + 4*t^2) + (Y + (J + 2*t*Y + (s+S)*(2*a+Y)))

def lossCap (t a s S Y J p : ℝ) :=
  J + 2*t*Y + (s^2*p + 4*a^2 + (2*s+S)*Y)

theorem cluster_pair (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (he : ∀ i, ann i ψ = m i • ψ + field V T i ψ - loss m V T ψ i)
    (hm : ∀ i, ‖m i‖ ≤ t) (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hv : ∀ i j, ‖V i j‖ ≤ 2*t^2)
    (ha : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s)
    (hsym : ∀ i j k, T i j k = T i k j) (hT : ∀ i, PairBounds m (T i) H C S)
    (hj : ∀ i, size (T i i + (2*m i) • V i) ≤ J)
    (hs' : s ≤ 1/4) (hr : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4*a) (i j : X) :
    ‖ann i (ann j ψ)‖ ≤ pairCap t a s S (H+C+S*(t+12*a)) J := by
  have ha₀ := (rms_nonneg _).trans (ha i)
  have hs₀ := (size_nonneg _).trans (hs i)
  have ht := (norm_nonneg _).trans (hm i)
  have hS := (mass₂_nonneg _).trans (hT i).sum
  have hp : ‖put (V j) ψ‖ ≤ 2*a := by
    refine (centered_put hf hu (ho j) hr).trans ?_
    linarith only [ha j,mul_le_mul_of_nonneg_right ((hs j).trans hs') ha₀]
  let Y := H+C+S*(t+12*a)
  have hq : ‖quad (T j) ψ‖ ≤ Y :=
    (field_norm hf hu (by positivity) ht hm hr hsym hT j).trans_eq (by unfold Y; ring)
  have hw : ‖field V T j ψ‖ ≤ 2*a+Y := (norm_add_le _ _).trans (add_le_add hp hq)
  have hl : ‖loss m V T ψ j‖ ≤ J + 2*t*Y + (s+S)*(2*a+Y) :=
    field_error hu (hm j) (hj j) hq ((field_op hs hT j _).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))) j
  have hh : ‖ann j ψ - (m j • ψ + put (V j) ψ)‖ ≤ Y + (J + 2*t*Y + (s+S)*(2*a+Y)) := by
    rw [residual (he j)]
    exact (norm_sub_le _ _).trans (add_le_add hq hl)
  exact shrinking_pair hf hu hm hr (hv j) (hs j) hp hh i

theorem cluster_loss (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (hm : ∀ i, ‖m i‖ ≤ t) (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (ha : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s)
    (hsym : ∀ i j k, T i j k = T i k j) (hT : ∀ i, PairBounds m (T i) H C S)
    (hj : ∀ i, size (T i i + (2*m i) • V i) ≤ J)
    (hs' : s ≤ 1/4) (hr : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4*a)
    {p : ℝ} (hp : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p) (i : X) :
    ‖loss m V T ψ i‖ ≤ lossCap t a s S (H+C+S*(t+12*a)) J p := by
  have ha₀ := (rms_nonneg _).trans (ha i)
  have ht := (norm_nonneg _).trans (hm i)
  have hq : ‖quad (T i) ψ‖ ≤ H+C+S*(t+12*a) :=
    (field_norm hf hu (by positivity) ht hm hr hsym hT i).trans_eq (by ring)
  have hw := square_field hf hu (hs i) (ha i) (ho i) hr hp
    ((norm_nonneg _).trans (hp i i)) hs'
  exact field_error hu (hm i) (hj i) hq (mixed_field (hs i) (hT i).sum hq hw) i

end HC
end Moat
