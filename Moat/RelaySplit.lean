module

public import Moat.RelayForward

/-! # The two orientations of a translated rank-one mask
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Relay
open Moat.Dual Moat.Spectral Moat.Localized Moat.Aperture Moat.Chords Moat.Across

variable {L : ℕ} [NeZero L] {I J A X : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype X]
    {D C r d t a b : ℝ} {v : Site L → I → Ink L}
    {M : Family L Unit I} {ψ : Wave (Site L)} {N : ℕ} {rep : Repulsion}
    {p f : I → Site L → ℝ} {g : Site L → ℝ}

open Moat.Pane Moat.Cloud Moat.SpanPair
variable {S R Z Y : Finset (Site L)} {k q z i : Site L} {τ : ℝ}


variable {m : Site L → ℝ} {T : Family L Unit (Site L)}

def frontDiff (Z : Finset (Site L)) (g : Site L → ℝ) (z i k : Site L) :=
  Screen.front Z g i k - Screen.front Z g i (k+z)

def step (m : Site L → ℝ) (z k : Site L) := m k-m (k+z)

theorem front_diff (hz : Frame r Z) (hg : Tame r g) (k z : Site L) :
    ∑ i, (frontDiff Z g z i k)^2 ≤
      (10^7*(gap (k+z) k/r))^2 := by
  let v (q i : Site L) := g q * Pane.kernel Z (q-i)
  have hv (q : Site L) : Few (4000000*Z.card) (v q) := (hz.few q).prod (fun _ => g q)
  have he (i : Site L) : |v k i - v (k+z) i| ≤ 1100*gap (k+z) k/r := by
    unfold v
    refine (abs_sub_le _ (g (k+z)*Pane.kernel Z (k-i)) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (limits _ _)).trans (hg.2.2 _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg.bound _)).trans (hz.lip _ _))).trans ?_
    rw [←add_div,gap_comm (k+z) k]
    apply div_le_div_of_nonneg_right _ hz.1.le
    simp only [sub_eq_add_neg]
    linarith only [gap_shift k (k+z) (-i),gap_nonneg k (k+z)]
  have h₁ (i k : Site L) : Screen.front Z g i k = v k i / √(Z.card:ℝ) := by
    unfold v
    rw [Screen.front,Pane.kernel,mul_comm]
  simp only [frontDiff,h₁,←sub_div,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [div_le_iff₀ hz.pos ]
  refine (((hv _).sub (hv _)).squares he).trans ?_
  rw [show 1100*gap (k+z) k/r = 1100*(gap (k+z) k/r) by ring,mul_pow,mul_pow]
  linarith only [show 0 ≤ Z.card*(gap (k+z) k/r)^2 by positivity]

theorem active (h : Frame r Z) (he : gap (k+z) k ≤ r)
    (hm : frontDiff Z g z i k ≠ 0) : gap k i ≤ 15*r := by
  by_cases hx : Pane.kernel Z (k-i) = 0
  · have hp : Pane.kernel Z (k+z-i) ≠ 0 := fun hn => hm (by
      rw [frontDiff,Screen.front,Screen.front,←Pane.kernel,hx,hn,zero_mul,zero_mul,sub_self])
    linarith only [gap_tri k (k+z) i,h.live hp,he,gap_comm (k+z) k]
  linarith only [h.live hx,h.1]

def rankFee (L : ℕ) (r t N : ℝ) := √(r*t*volume L)+√N

theorem rank_fee (hr : 0 < r) (ht : 0 < t) {m n x : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ha : 0 ≤ a)
    (hh : x^2 ≤ (100000*r*t*volume L+1024*n)*(a^2*m)) :
    |x| ≤ 1000*a*rankFee L r t n*√m := by
  have := volume_pos L
  unfold rankFee
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_pow (1000:ℝ),sq_sqrt hm,add_sq,
    sq_sqrt (by positivity : 0 ≤ r*t*volume L),sq_sqrt hn]
  refine hh.trans ?_
  linarith only [show 0 ≤ r*t*volume L*a^2*m by positivity,
    show 0 ≤ n*a^2*m by positivity,show 0 ≤ a^2*√(r*t*volume L)*√n*m by positivity]

theorem first (hu : ‖ψ‖ = 1) (hm : Free T) (hz : Frame r Z) (hg : UnitMask g)
    (hr : R ⊆ shell L t) (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r)
    (hL : 1 ≤ t*L) (ha : 0 ≤ a) (hf : ∀ k ∈ S, |m k| ≤ a) :
    |line T ψ (cut S m) (fun i => cut R (Screen.front Z g i))| ≤
      1000*a*rankFee L r t (occ ψ R)*√(occ ψ S) := by
  apply rank_fee hz.1 ht (occ_nonneg ..) (occ_nonneg ..) ha
  have he := near_leg hu hm hz hg hr ht ht' htr hL (cut S m)
  have hh := hz.1
  have hv := volume_pos L
  have hn := occ_nonneg ψ R
  rw [mul_comm (100000*r*t*_+_)]
  exact he.trans (mul_le_mul (cap ψ S _ hf)
    (by linarith only [hn,show 0 ≤ r*t*volume L by positivity])
    (by positivity) (mul_nonneg (sq_nonneg _) (occ_nonneg ..)))

theorem second (hu : ‖ψ‖ = 1) (hm : Free T) (hg : UnitMask m)
    {F : Site L → Site L → ℝ} (hc : ∀ i k, F i k ≠ 0 → gap k i ≤ 15*r)
    (hr : R ⊆ shell L t) (ht : 0 < t) (htr : t ≤ r) (hr' : r ≤ 1/1000)
    (hL : 1 ≤ t*L) (ha : 0 ≤ a) (hf : ∀ k, ∑ i, F i k ^ 2 ≤ a^2) :
    |line T ψ (cut R m) (fun i => cut S (F i))| ≤
      1000*a*rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hh := ht.trans_le htr
  have hv := volume_pos L
  have hw : ∀ i k, cut S (F i) k ≠ 0 → gap k i ≤ 15*r := by
    intro i k he
    exact hc i k (fun hn => he (by simp [cut,hn]))
  have hm' : UnitMask (cut R m) := fun q => by
    by_cases hq : q ∈ R
    · simpa only [cut,ite_eq_left hq] using hg q
    simp [cut,hq]
  have hh' (q : Site L) (he : cut R m q ≠ 0) : q ∈ shell L t :=
    hr (by_contra fun hq => he (by simp [cut,hq]))
  apply rank_fee hh ht (occ_nonneg ..) (occ_nonneg ..) ha
  have he := remote (f:=fun i => cut S (F i)) hu hm id hw hm' hh' ht (by linarith)
    (by linarith) (by linarith) hL (by linarith only [hL,mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg L)])
  have hx := cap ψ R m (a:=1) (fun k _ => by rw [abs_of_nonneg (hg k).1];exact (hg k).2)
  rw [one_pow,one_mul] at hx
  refine he.trans (mul_le_mul (by linarith only [hx,show 0 ≤ r*t*volume L by positivity])
    (sum_mass_le ψ _ (fun i k hk => by simp [cut,hk]) ?_) (sum_nonneg fun _ _ => mass_nonneg ..)
    (add_nonneg (by positivity) (mul_nonneg (by norm_num) (occ_nonneg ..))))
  intro k
  by_cases hn : k ∈ S
  · simpa only [cut,ite_eq_left hn] using hf k
  simpa [cut,hn] using sq_nonneg a

end Relay
end Moat
