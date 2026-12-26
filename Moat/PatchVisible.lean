module

public import Moat.PatchCell
public import Moat.FringeWindow

/-! # Transverse localization of the central difference and of translated rows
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
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}

omit [NeZero L] in
theorem origin_of_live (h : Data α η A C d F) (hn : F k l ≠ 0)
    (hb : radius k l + gap p (k+l) ≤ b) : Origin α b p := by
  obtain ⟨o,u,w,ho,ha,_,_,hj,_⟩ := h.live _ _ hn
  have hk : height k ≤ b := (le_add_of_nonneg_right (height_nonneg l)).trans
    ((le_add_of_nonneg_right (gap_nonneg ..)).trans hb)
  have hl : height l ≤ b := (le_add_of_nonneg_left (height_nonneg k)).trans
    ((le_add_of_nonneg_right (gap_nonneg ..)).trans hb)
  have hg := (le_add_of_nonneg_left (radius_nonneg ..)).trans hb
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨o,u,w,ha,hj,hk,hl,hg⟩
  exact ⟨o,u,w,ha,hj,hl,hk,by rw [add_comm];exact hg⟩

theorem origin_shift {P : Site L} (h : Data α η A C d F)
    (hn : lift α C F P ≠ 0) (hg : gap p P ≤ 2*t) (hr : radius (p-q) q ≤ 4*t) :
    Origin α (8*t) p := by
  have he := best_le P (p-q,q)
  simp only [distanceTo,sub_add_cancel,gap_comm P p] at he
  refine origin_of_live h (h.witness hn).1 ?_
  linarith only [hg,hr,he,gap_tri p P ((best P).1+(best P).2)]

def change (Z : Finset (Site L)) (U : Site L → J → ℝ) (p : Site L) (i : J) :=
  (∑ z ∈ Z, (U p i - U (p+z) i))/(Z.card:ℝ)

omit [NeZero L] [Fintype J] in
theorem change_eq (hz : 0 < (Z.card:ℝ)) (U : Site L → J → ℝ) :
    Lens.raw U - smear Z (Lens.raw U) = Lens.raw (change Z U) := by
  funext i j k q
  simp only [Pi.sub_apply,smear_value,Lens.raw,change,add_right_comm k _ q,
    sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hz.ne']

theorem shift_size {z : Site L} (h : gap z 0 ≤ b) (p : Site L) : gap p (p+z) ≤ 2*b := by
  rw [gap_comm,add_comm]
  simpa only [zero_add] using (gap_shift z 0 p).trans (by linarith only [h] : 2*gap z 0 ≤ 2*b)

theorem change_bound (h : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hz : 0 < (Z.card:ℝ)) (hZ : ∀ z ∈ Z, gap z 0 ≤ b) (p : Site L) :
    ∑ i, change Z (lift α C F) p i ^ 2 ≤ weight α C B * (2*b)^2 := by
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans (hs p p)
  have hw : 0 ≤ weight α C B := by rw [weight]; positivity
  have hi (z : Site L) (hz : z ∈ Z) :
      ∑ i, (lift α C F p i - lift α C F (p+z) i)^2 ≤ weight α C B * (2*b)^2 :=
    (h.increment hs ..).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gap_nonneg ..) (shift_size (hZ z hz) p) 2) hw)
  simp only [change,div_pow,←sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun i _ => Lens.linear_CS Z
    (fun z => lift α C F p i - lift α C F (p+z) i)).trans ?_
  rw [←mul_sum,sum_comm]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum hi) hz.le).trans_eq
    (by rw [sum_const,nsmul_eq_mul];ring)

theorem detect (h : Data α η A C d F) (ht : 0 ≤ t) (hr : radius (p-q) q ≤ 4*t)
    (hi : error α C F p q i ≠ 0) : Origin α (8*t) p := by
  by_cases hf : F (p-q) q = 0
  · refine origin_shift h (q:=q) (P:=p) (fun he => hi ?_) (by rw [gap_zero];linarith) hr
    simp [error,hf,he]
  exact origin_of_live h hf (by rw [sub_add_cancel,gap_zero]; linarith only [hr,ht])

theorem detect_shift (h : Data α η A C d F) (ht : 0 ≤ t) (hr : radius (p-q) q ≤ 4*t)
    (hZ : ∀ z ∈ Z, gap z 0 ≤ t) (hi : change Z (lift α C F) p i ≠ 0) : Origin α (8*t) p := by
  by_contra hn
  have hh (P : Site L) (hP : gap p P ≤ 2*t) : lift α C F P = 0 :=
    not_ne_iff.mp fun hh => hn (origin_shift h hh hP hr)
  apply hi
  rw [change,sum_eq_zero,zero_div]
  intro z hz
  rw [hh p (by rw [gap_zero];linarith),hh _ (shift_size (hZ z hz) p),sub_self]

omit [Fintype J] in
theorem close (hZ : ∀ z ∈ Z, gap z 0 ≤ t)
    (hS : ∀ k ∈ S, height k ≤ t) (hR : ∀ q ∈ R, height q ≤ t)
    (he : Visible Z S R W p q) : radius (p-q) q ≤ 4*t := by
  obtain ⟨hq,k,hk,z,hz,rfl,_⟩ := he
  rw [add_right_comm,add_sub_cancel_right,radius]
  linarith only [hS _ hk,hR _ hq,change_g (k+z) k,shift_size (hZ z hz) k,gap_comm k (k+z)]

omit [Fintype J] in
theorem localized (hα : 0 < α) (ht : 0 < t)
    (hZ : ∀ z ∈ Z, gap z 0 ≤ t)
    (hS : ∀ k ∈ S, height k ≤ t) (hR : ∀ q ∈ R, height q ≤ t)
    (hw : ∀ p q i, radius (p-q) q ≤ 4*t → W p q i ≠ 0 → Origin α (8*t) p)
    (p : Site L) : Cluster (Visible Z S R W p) (8*Fringe.factor α) t := by
  have he : Cluster (Visible Z S R W p) (Fringe.factor α) (8*t) := by
    refine Fringe.cluster (p:=p) hα (by positivity) fun q hq => ?_
    have hr := close hZ hS hR hq
    obtain ⟨hq,k,hk,z,hz,rfl,i,hi⟩ := hq
    refine ⟨hw _ _ i hr hi,(hR _ hq).trans (by linarith),k,(hS _ hk).trans (by linarith),?_⟩
    rw [gap_comm]
    linarith only [shift_size (hZ z hz) (k+q),ht]
  unfold Cluster at *
  rwa [show 8*Fringe.factor α*t = Fringe.factor α*(8*t) by ring]

end Patchwork
end Moat
