module

public import Moat.TrimerGrad
public import Moat.Bootstrap

/-! # Variational estimate including the three-site correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {L M K : ℕ} [NeZero L]

def quadMap {X : Type} [Fintype X] (ψ : Wave X) : Pair X →ₗ[ℂ] Wave X where
  toFun A := quad A ψ
  map_add' := by
    intro A B
    simp [quad_apply,put₂_apply,put_apply,add_smul,sum_add_distrib,smul_add]
  map_smul' := by
    intro z A
    simp [quad_apply,put₂_apply,put_apply,smul_sum,smul_smul,mul_left_comm z]

omit [NeZero L] in
theorem stencil_symmetric {T : Triple (Site L)}
    (hs : ∀ i j k, T i j k = T i k j) (x i j : Site L) :
    stencil T x i j = stencil T x j i := by
  simp only [stencil,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,show ∀ y, T y i j = T y j i
    from fun _ => hs _ i j]

variable {V : Pair (Site L)} {T : Triple (Site L)} {m : Site L → ℂ}
    {ψ : Wave (Site L)} {t a s b d H C S J H' C' S' p E : ℝ}

theorem residual_bound (hf : Fits .hard ψ) (hu : ‖ψ‖ = 1)
    (he : ∀ i, ann i ψ = m i • ψ + field V T i ψ - loss m V T ψ i)
    (hsym : ∀ i j k, T i j k = T i k j)
    (hT' : ∀ i, PairBounds m (stencil T i) H' C' S')
    (hr : ∀ i, ‖ann i ψ - m i • ψ‖ ≤ 4*a) (hp : ∀ i j, ‖ann i (ann j ψ)‖ ≤ p)
    (hl : ∀ i, ‖loss m V T ψ i‖ ≤ E) (x : Site L) :
    ‖stencil (fun i => ann i ψ - (m i • ψ + put (V i) ψ)) x‖ ≤
      H' + C' + S'*(8*a+p) + 3*E := by
  have heq : (fun i => ann i ψ - (m i • ψ + put (V i) ψ)) =
      fun i => quadMap ψ (T i) - loss m V T ψ i := funext fun i => residual (he i)
  rw [heq,stencil_sub,stencil_map]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (stencil_small _ hl x))
  exact (quad_le hf hu ((norm_nonneg _).trans (hr x)) ((norm_nonneg _).trans (hp x x))
    hr hp (stencil_symmetric hsym x) (hT' x)).trans_eq (by ring)

def clusterCap (t a s b d H C S J H' C' S' : ℝ) :=
  let Y := H+C+S*(t+12*a)
  let p := pairCap t a s S Y J
  d*(4*a)+b+(H'+C'+S'*(8*a+p) + 3*lossCap t a s S Y J p)

theorem cluster_upper (u : Repulsion) {n : ℝ} (hn : 0 < n) (hn' : n < 1)
    (hm : ∀ i, ‖m i‖ = t) (hg : ∀ i, stencil m i = 0)
    (h : ∀ i j, V i j = V j i) (hdiag : ∀ i, V i i = -(m i)^2)
    (ho : ∀ i, ∑ j, conj (V i j) * m j = 0)
    (hv : ∀ i j, ‖V i j‖ ≤ 2*t^2)
    (ha : ∀ i, rms (V i) ≤ a) (hs : ∀ i, size (V i) ≤ s)
    (hb : ∀ i, rms (stencil V i) ≤ b) (hd : ∀ i, size (stencil V i) ≤ d)
    (hswap : ∀ i j, T i j = T j i) (hsym : ∀ i j k, T i j k = T i k j)
    (hT : ∀ i, PairBounds m (T i) H C S)
    (hT' : ∀ i, PairBounds m (stencil T i) H' C' S')
    (hj : ∀ i, size (T i i + (2*m i) • V i) ≤ J)
    (ht' : t ≤ 1/4) (hs' : s+3*S ≤ 1/8) (hc : H+C+S*t ≤ a/4) (hj' : J ≤ a/4)
    (hta : 8*a ≤ t) (hnt : n ≤ (t/2)^2) :
    reduced u n ≤ clusterCap t a s b d H C S J H' C' S' ^ 2 + 100 / L := by
  obtain ⟨ψ,hf,hu,he⟩ := clusters m h hswap hsym hdiag
  have hm' (i) := (hm i).le
  change ∀ i, ann i ψ = m i • ψ + field V T i ψ - loss m V T ψ i at he
  have hr := cluster_deviation hf hu he hm' ho ha hs hsym hT hj ht' hs' hc hj'
  have hss : s ≤ 1/4 := by linarith [(mass₂_nonneg _).trans (hT 0).sum]
  have hp := cluster_pair hf hu he hm' ho hv ha hs hsym hT hj hss hr
  have hl := cluster_loss hf hu hm' ho ha hs hsym hT hj hss hr hp
  have he' := residual_bound hf hu he hsym hT' hr hp hl
  refine trial_pointwise u hf hu hn hn'
    (fun i => hnt.trans (density_of_deviation hu hm hta hr i)) (fun i =>
      pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  exact stencil_trial hf hu hg ho hr ((rms_nonneg _).trans (ha 0)) he' hd hb i

def trimerCap (t a s b d D P : ℝ) :=
  clusterCap t a s b d (6*t*D*a) (6*t^2*D*a) (6*t*D*s) (8*t^3*D)
    (8*P*t*a+4*D*t*b) (18*t^2*D*a) (18*t*D*s)

theorem trimer_upper (u : Repulsion) {n D P : ℝ} (hn : 0 < n) (hn' : n < 1)
    (hL : L = 64*M*K) (hM : 0 < M) (hK : 0 < K)
    {f : Site L → ℂ} (hf₀ : f 0 = 1) (he : ∀ x, f (-x) = f x)
    (hD : size f ≤ D) (hP : ∀ d, Step d → rms (delta d f) ≤ P)
    (hat : amplitude t M ≤ a) (hst : 64*M*amplitude t M ≤ s)
    (hbt : 3 * amplitude t M / M ≤ b) (hdt : 192*amplitude t M ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hs' : s+3*(6*t*D*s) ≤ 1/8)
    (hc : 6*t*D*a + 6*t^2*D*a + 6*t*D*s*t ≤ a/4) (hj' : 8*t^3*D ≤ a/4)
    (hta : 8*a ≤ t) (hnt : n ≤ (t/2)^2) :
    reduced u n ≤ trimerCap t a s b d D P ^ 2 + 100 / L := by
  obtain ⟨m,V,hm,hg,h,hdiag,ho,hv,hav,hsv,hbv,hdv⟩ := kernel_exists hL hM hK ht
  have ha (i) := (hav i).trans hat
  have hs (i) := (hsv i).trans hst
  have hb (i) := (hbv i).trans hbt
  have hd (i) := (hdv i).trans hdt
  have hml (i) := (hm i).le
  exact cluster_upper u hn hn' hm hg h hdiag ho hv ha hs hb hd
    (trimer_swap he h m) (trimer_symm m f V) (trimer_bounds hD hml ho ha hs)
    (trimer_kinetic hg hml ho ha hs hb hD hP) (diagonal_error hf₀ he h hD hml hv)
    ht' hs' hc hj' hta hnt

end HC
end Moat
