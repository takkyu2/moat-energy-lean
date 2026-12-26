module

public import Moat.ScatterInput

/-! # A canonical trial with only low band sums as variational inputs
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

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

variable {L t w W U' I M m n A J G v : ℝ} {R : ℕ}

theorem choice (hK : r*π ≤ ∫ z in Atlas.cut K, profile z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L)
    (ha : 0 < a) (hw : 0 < w) (hc : 1 ≤ b) (ht : 0 ≤ t)
    (ht' : (1+a)*t^2/(r^4*L) ≤ b*w^2)
    (ho : 0 < I) (hv : volume B * (w*I) ≤ ∑ p : Site B, weight δ U w p)
    (hW : 0 < W) (hU : U' ≤ h) (hv' : volume B * (W*I) ≤ ∑ p : Site B, weight δ U' W p)
    (hm : Scatter.ceiling δ/(W*I) ≤ M) (hn : 0 ≤ m) (hm' : m*(10/(B*h)) ≤ M/volume B)
    (hcol : ∀ i : ZMod B, (∑ j, weight δ U w (i,j)) ≤ m*(volume B*(w*I))) :
    ∃ (f : Site B → ℝ) (T : Duet.Kernel B), (∀ p, f (-p) = f p) ∧ (∑ p, f p = t^2) ∧
      Duet.Full (Duet.tip B) T ∧ Duet.level f T ≤ localBound δ h w I M t ∧
      Duet.strain t f T ≤ pairBound δ h w I M t ∧
      Duet.expense (Duet.tip B) f T ≤ energyBound C a b w I M t := by
  let f := scaled t (weight (B := B) δ U w)
  let g := scaled 1 (weight (B := B) δ U' W)
  have hf : ∀ p, 0 ≤ f p := scaled_pos _ (positive _ _ _)
  have hg : ∀ p, 0 ≤ g p := scaled_pos _ (positive _ _ _)
  have hs : ∑ p, f p = t^2 := scaled_sum _ ((mul_pos (volume_pos B) (mul_pos hw ho)).trans_le hv)
  have hg' : ∑ p, g p = 1 := by
    simpa using scaled_sum 1 ((mul_pos (volume_pos B) (mul_pos hW ho)).trans_le hv')
  have h₁ (p) (h : f p ≠ 0) : Low δ U p := support (scaled_support h)
  have h₂ (p) (he : g p ≠ 0) : |Duet.band p| ≤ h := (support (scaled_support he)).2.trans hU
  have h₃ (p : Site B) : g p ≤ M/volume B :=
    (capped_normalized s.axis hW ho hv' p).trans (div_le_div_of_nonneg_right hm (volume_pos B).le)
  have h₄ : Duet.first f ≤ normBound δ w I t :=
    scaled_first (positive _ _ _) (capped s.axis U hw) (ceiling_pos s.axis).le (mul_pos hw ho) hv t
  let T := Weave.kernel (Duet.tip B) t g f (prob C U h D)
  have h₅ := s.small_size hK hL hl ht hf hs h₁ hg hg' h₃ h₄
  refine ⟨f,T,scaled_sym t (Scatter.even s.even δ U w),hs,kernel_sym ..,
    add_le_add h₄ (div_le_div_of_nonneg_right h₅ (by norm_num)),?_,?_⟩
  · exact s.small_contact hK hL hl ht hf hs h₁ hg hg' h₃ h₅
      (scaled_column hcol hn (mul_pos hw ho) hv t) hn hm'
  · exact (s.correction hK hL hl ht hf hs h₁ hg hg' h₃ h₂ ha).trans
      (add_le_add (s.low_sum hK hL hl ha hw hc ht' ho hv) le_rfl)

theorem trial (u : Repulsion) (hK : r*π ≤ ∫ z in Atlas.cut K, profile z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L)
    (ha : 0 < a) (hw : 0 < w) (hc : 1 ≤ b) (ht : 0 ≤ t)
    (ht' : (1+a)*t^2/(r^4*L) ≤ b*w^2)
    (ho : 0 < I) (hv : volume B * (w*I) ≤ ∑ p : Site B, weight δ U w p)
    (hW : 0 < W) (hU : U' ≤ h) (hv' : volume B * (W*I) ≤ ∑ p : Site B, weight δ U' W p)
    (hm : Scatter.ceiling δ/(W*I) ≤ M) (hn : 0 ≤ m) (hm' : m*(10/(B*h)) ≤ M/volume B)
    (hcol : ∀ i : ZMod B, (∑ j, weight δ U w (i,j)) ≤ m*(volume B*(w*I)))
    (hr : 0 < R) (hb : 2*R ≤ B)
    (hA : localBound δ h w I M t ≤ A^2) (hA' : 0 ≤ A)
    (hJ : pairBound δ h w I M t ≤ J^2) (hJ' : 0 ≤ J)
    (hG : energyBound C a b w I M t ≤ G^2) (hG' : 0 ≤ G)
    (h₀ : 0 < n) (h₁ : n < 1) (hs : 4*(Duet.overhead B A * A) ≤ t)
    (hmass : n + Duet.loss R B t A J ≤ (t-4*(Duet.overhead B A * A))^2) (hprice : 0 < v) :
    reduced u n ≤ (1+9/v)*Duet.cost R B A G + (9+v)*Duet.loss R B t A J := by
  obtain ⟨f,T,he,hsum,hfull,hlev,hpair,hkin⟩ := s.choice hK hL hl ha hw hc ht ht' ho hv hW hU hv'
    hm hn hm' hcol
  exact Duet.trial u hr hb (Duet.axis s.box) he hfull hsum ht (hlev.trans hA) hA'
    (hpair.trans hJ) hJ' (hkin.trans hG) hG' h₀ h₁ hs hmass hprice

end Range
end Scatter
end Moat
