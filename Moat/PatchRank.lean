module

public import Moat.PatchTrim
public import Moat.RelayRect
public import Moat.ApertureCount

/-! # A Gram estimate on one thin annulus for translated packet families
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Patchwork
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}

structure Packet (d r X P A : ℝ) (f : I → Site L → ℝ) : Prop where
  scale : 0 < d
  amplitude : 0 < X
  count : 0 ≤ P
  cost : P*X^2 ≤ A
  pos : ∀ i k, 0 ≤ f i k
  thin : ∀ k, Sparse P (fun i => f i k)
  regular : ∀ i, Jet.Smooth d X (fun _ => True) (f i)
  localize : ∀ i, ∃ z, ∀ k, f i k ≠ 0 → gap k z ≤ r

omit [NeZero L] in
theorem Sparse.linear {f : J → ℝ} (hf : Sparse B f) (hX : 0 ≤ X)
    (he : ∀ i, |f i| ≤ X) : ∑ i, |f i| ≤ B*X := by
  refine (bounded_sum _ (S:=univ.filter fun i => f i ≠ 0)
    (fun i hi => by simp at hi; simp [hi]) he).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hf hX

variable (hf : Packet d r X P A f)
include hf

omit [NeZero L] in
theorem Packet.nonneg : 0 ≤ A :=
  (mul_nonneg hf.count (sq_nonneg X)).trans hf.cost

omit [NeZero L] in
theorem Packet.sq (k : Site L) : ∑ i, (f i k)^2 ≤ A :=
  ((hf.thin k).squares (fun i => (hf.regular i).size k trivial)).trans hf.cost

theorem Packet.row (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r) (hL : 1 ≤ t*L)
    (hR : R ⊆ shell L t) (x : Site L) :
    RowBound (packets (fun i => cut R (f i)) x) (A * (48*r*t)) := by
  apply packet_rows
  intro i
  obtain ⟨w,hw⟩ := hf.localize i
  refine (bounded_sum _ (S:=Aperture.window w r t) (a:=A) ?_ ?_).trans ?_
  · intro k hk
    by_cases he : k ∈ R
    · have hn : f i k = 0 := not_ne_iff.mp fun h => hk (mem_filter.mpr ⟨hR he,hw k h⟩)
      simp [cut,he,hn]
    simp [cut,he]
  · intro k
    by_cases he : k ∈ R
    · simp only [cut,ite_eq_left he]
      have hu : ∀ j, |f j k| ≤ X := fun j => (hf.regular j).size k trivial
      exact (mul_le_mul (hu i) ((hf.thin k).linear hf.amplitude.le hu)
        (sum_nonneg fun _ _ => abs_nonneg _) hf.amplitude.le).trans
        ((le_of_eq (by ring : X*(P*X) = P*X^2)).trans hf.cost)
    simpa [cut,he] using hf.nonneg
  · rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left (Aperture.window_count _ ht ht' htr hL) hf.nonneg

theorem Packet.shift_sq (hz : gap z 0 ≤ t) (k : Site L) :
    ∑ i, (f i k - f i (k+z))^2 ≤ 8*A*(t/d)^2 := by
  have hu := hf.scale
  have hx := hf.amplitude
  refine (((hf.thin k).sub (hf.thin (k+z))).squares (A:=X*(2*t)/d)
    (fun i => ((hf.regular i).lip _ _ trivial trivial).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (shift_size hz k) hx.le) hu.le))).trans ?_
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.cost
    (by norm_num : (0:ℝ) ≤ 8)) (sq_nonneg (t/d)) using 1
  ring

omit hf in
theorem mass_cut (ψ : Wave (Site L)) (hs : ∀ k, ∑ i, (f i k)^2 ≤ A)
    (ha : 0 ≤ A) (S : Finset (Site L)) :
    ∑ i, Spectral.mass ψ (cut S (f i)) ≤ A * occ ψ S := by
  apply sum_mass_le _ _ (fun _ _ he => by simp [cut,he])
  intro k
  by_cases he : k ∈ S
  · simpa only [cut,ite_eq_left he] using hs k
  simpa [cut,he] using ha

def deltaLeg (z : Site L) (f : I → Site L → ℝ) (i : I) (k : Site L) :=
  f i k - f i (k+z)

def price (L : ℕ) (A d r t E : ℝ) := 32*A*(t/d)*(√(r*t)+E)*√(volume L)

theorem Packet.drift (hg : Packet d r Y Q A g) (hψ : State σ N ψ)
    {M : Family L I J} (hm : Free M) (hE : 0 ≤ E) (hn : (N:ℝ) ≤ E^2*volume L)
    (ht : 0 < t) (ht' : t ≤ 1/100) (htr : t ≤ r) (hL : 1 ≤ t*L) (hz : gap z 0 ≤ t) :
    Side.Charged (model ψ M (deltaLeg z f) g) ψ (shell L t) (price L A d r t E) := by
  intro S R _ hR
  rw [model_rect]
  have ha := hf.nonneg
  have hd := hf.scale
  have hr := ht.trans_le htr
  have hv := volume_pos L
  have ho := occ_nonneg ψ S
  have hu := hm.probe_le hψ.unit (fun i => cut S (deltaLeg z f i)) _
    (by positivity) (hg.row ht ht' htr hL hR)
  have hs := mass_cut ψ (f:=deltaLeg z f) (hf.shift_sq hz) (by positivity) S
  have hb := (mass_cut ψ hg.sq ha R).trans (mul_le_mul_of_nonneg_left ((occ_le hψ R).trans hn) ha)
  refine le_of_sq_le_sq ?_ (by unfold price; positivity)
  rw [sq_abs,tracePair]
  refine hu.trans ((mul_le_mul hs (add_le_add le_rfl hb)
    (add_nonneg (by positivity) (sum_nonneg fun _ _ => mass_nonneg ..)) (by positivity)).trans ?_)
  simp only [price,mul_pow,sq_sqrt hv.le,sq_sqrt ho]
  have he : 8*(96*(r*t) + E^2) ≤ 32^2*(√(r*t)+E)^2 := by
    nlinarith only [sq_sqrt (mul_nonneg hr.le ht.le),mul_nonneg (sqrt_nonneg (r*t)) hE,
      mul_nonneg hr.le ht.le,sq_nonneg E]
  convert mul_le_mul_of_nonneg_right he (show 0 ≤ A^2*(t/d)^2*occ ψ S*volume L by positivity)
    using 1 <;> ring

end Patchwork
end Moat
