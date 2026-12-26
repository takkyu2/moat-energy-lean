module

public import Moat.SpanData

/-! # Exact annular decomposition of the remote reading with bounded overlap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Fan
open Moat.Dual Moat.Spectral Moat.Record Moat.Chords Moat.Across
open Moat.Pane Moat.Cloud Moat.SpanPair

variable {L N j m : ℕ} [NeZero L] {ψ : Wave (Site L)} {T : Tag L}
    {r d τ t h w a b : ℝ} {Z : Finset (Site L)} {k l : Site L}
    {f g : Site L → ℝ}

def band (τ : ℝ) (k : Site L) := near (4*τ) k-near τ k

def mate (d τ : ℝ) (k : Site L) :=
  if τ/2 ≤ |s k.2| ∧ |s k.2| ≤ 16*τ then far d k else 0

omit [NeZero L] in
theorem band_unit (ht : 0 < τ) : UnitMask (band (L:=L) τ) := by
  intro k
  refine ⟨sub_nonneg.mpr ?_, (sub_le_self _ (near_range τ k).1).trans (near_range ..).2⟩
  by_cases hk : |s k.2| ≤ 4*τ
  · unfold near
    rw [shade_core (by positivity : 0 < 4*τ) hk]
    exact (shade_range ..).2
  unfold near
  rw [shade_off ht (by linarith : 2*τ ≤ |s k.2|)]
  exact (shade_range ..).1

omit [NeZero L] in
theorem band_active (ht : 0 < τ) (hk : band τ k ≠ 0) : τ ≤ |s k.2| ∧ |s k.2| ≤ 8*τ := by
  unfold band near at hk
  constructor
  · by_contra! hn
    rw [shade_core ht hn.le,shade_core (by positivity : 0 < 4*τ) (by linarith),
      sub_self] at hk
    contradiction
  by_contra! hn
  rw [shade_off ht (by linarith),shade_off (by positivity : 0 < 4*τ) (by linarith),
    sub_self] at hk
  contradiction

omit [NeZero L] in
theorem tame_band (hr : 0 < r) (hτ : r ≤ τ) : Tame r (band (L:=L) τ) := by
  have ht := hr.trans_le hτ
  refine ⟨band_unit ht,fun k => by simp [band,near,ex],fun k q => ?_⟩
  have he {a : ℝ} (ha : r ≤ a) : |near a k-near a q| ≤ gap k q/r :=
    (shade_step (hr.trans_le ha) _ _).trans ((div_le_div_of_nonneg_right
      (sine_gap k q) (hr.trans_le ha).le).trans
      (div_le_div_of_nonneg_left (gap_nonneg ..) hr ha))
  rw [band,band,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (he (by linarith)) (he hτ)).trans ?_)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith [gap_nonneg k q]) hr.le

theorem sector (hz : Frame r Z) (hr : r ≤ d) (hd : 8*d ≤ τ) (ht : τ ≤ 1) :
    Sector r τ Z (near d) (band τ) := by
  have h₀ := hz.1.trans_le hr
  have hu : r ≤ τ := by linarith
  refine ⟨hz,tame_near _ hz.1 hr,tame_band hz.1 hu,hu,ht,fun k l hk hl => ?_⟩
  obtain ⟨hl₁,hl₂⟩ := band_active (hz.1.trans_le hu) hl
  have hh : |s k.2| ≤ 2*d := by
    by_contra! he
    exact hk (shade_off h₀ he.le)
  exact ⟨by linarith,hl₁,by linarith⟩

omit [NeZero L] in
theorem mate_unit (d τ : ℝ) : UnitMask (mate (L:=L) d τ) := by
  intro k
  rw [mate]
  split
  · exact far_range ..
  exact ⟨le_rfl,zero_le_one⟩

omit [NeZero L] in
theorem mate_active (hk : mate d τ k ≠ 0) :
    τ/2 ≤ |s k.2| ∧ |s k.2| ≤ 16*τ := by
  by_contra hn
  exact hk (by simp [mate,hn])

def width (d : ℝ) (i : ℕ) := 4^i*(8*d)

theorem width_base (hd : 0 < d) (i : ℕ) : 8*d ≤ width d i :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem width_pos (hd : 0 < d) (i : ℕ) : 0 < width d i := by unfold width; positivity

structure Cover (d : ℝ) (m : ℕ) : Prop where
  pos : 0 < d
  stop : 1 ≤ width d m
  top : ∀ i : Fin m, width d i ≤ 1

theorem cover (hd : 0 < d) (hj : 1 ≤ width d j) : ∃ m ≤ j, Cover d m := by
  have he : ∃ i : ℕ, 1 ≤ width d i := ⟨_,hj⟩
  exact ⟨Nat.find he,Nat.find_min' he hj,hd,Nat.find_spec he,
    fun i => (not_le.mp (Nat.find_min he i.isLt)).le⟩

omit [NeZero L] in
theorem Cover.total (hc : Cover d m) (k : Site L) :
    ∑ i : Fin m, band (width d i) k = far d k := by
  have h (i : ℕ) : band (width d i) k =
      near (width d (i+1)) k-near (width d i) k := by
    rw [band,width,width,pow_succ',mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => near (width d (i+1)) k-near (width d i) k),
    sum_range_sub (fun i => near (width d i) k),near,shade_core (width_pos hc.pos m)
      ((s_range _).trans hc.stop),far,show width d 0=8*d by simp [width]]

theorem separate (hd : 0 < d) {i n : ℕ} (hin : i+3 ≤ n) :
    32*width d i < width d n := by
  have he : (4:ℝ)^(i+3) ≤ 4^n := pow_le_pow_right₀ (by norm_num) hin
  rw [pow_add] at he
  unfold width
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 8*d),
    show 0 < (4:ℝ)^i*d by positivity]

omit [NeZero L] in
theorem overlap (hd : 0 < d) (m : ℕ) (l : Site L) :
    #{i : Fin m | mate d (width d i) l ≠ 0} ≤ 3 := by
  have h {i n : Fin m} (hi : mate d (width d i) l ≠ 0) (hn : mate d (width d n) l ≠ 0) :
      ¬ i.val+3 ≤ n.val := by
    intro hin
    linarith only [separate hd hin,(mate_active hi).2,(mate_active hn).1]
  rw [←card_range 3]
  refine card_le_card_of_injOn (fun i : Fin m => i.val%3)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_
  intro i hi n hn he
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hn).2
  have hi' := h h₁ h₂
  have hn' := h h₂ h₁
  change i.val%3 = n.val%3 at he
  exact Fin.ext (by omega)

open Moat.Opposite

theorem opposite_bound (he : gap (k+l) 0 ≤ 18*r) :
    |s l.2| ≤ 18*r+|s k.2| := by
  have hh : |s (k.2+l.2)| ≤ 18*r :=
    (Opposite.sine_bound _).trans ((le_add_of_nonneg_left (step_nonneg ..)).trans he)
  rw [(decode k.2 l.2).2]
  exact (abs_sub ..).trans (add_le_add ((abs_factor ..).trans hh)
    (by rw [mul_comm];exact abs_factor ..))

theorem companion (ht : 0 < τ) (hr : 100*r ≤ τ) (hk : band τ k ≠ 0)
    (he : gap (k+l) 0 ≤ 18*r) : mate d τ l = far d l := by
  obtain ⟨hu,hv⟩ := band_active ht hk
  have hx := opposite_bound he
  have hy := opposite_bound (k:=l) (l:=k) (by rw [add_comm];exact he)
  have hu' : τ/2 ≤ |s l.2| ∧ |s l.2| ≤ 16*τ := ⟨by linarith,by linarith⟩
  simp [mate,hu']

def leg (τ t : ℝ) : Site L → ℝ := cut (shell L t) (band τ)
def peer (d τ t : ℝ) : Site L → ℝ := cut (shell L t) (mate d τ)

theorem partition (hc : Cover d m) (hr : 100*r ≤ 8*d) (he : Bridge.Centered ψ T r)
    (w : ℝ) :
    Bridge.remotePair ψ T d w =
      ∑ i : Fin m, P ψ T (leg (width d i) w) (peer d (width d i) w) := by
  simp only [Bridge.remotePair,P,bill,rank]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  by_cases ha : Spectral.atom ψ T k l = 0
  · simp [ha]
  by_cases hk : k ∈ shell L w
  · by_cases hl : l ∈ shell L w
    · simp only [outerCut,leg,peer,cut,hk,hl,↓reduceIte]
      rw [←hc.total k,sum_mul,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hu : band (width d i) k = 0
      · simp [hu]
      rw [companion (width_pos hc.pos _) (hr.trans (width_base hc.pos _)) hu (he k l ha)]
    simp [outerCut,peer,cut,hl]
  simp [outerCut,leg,cut,hk]

open Moat.Screen

def register (Z : Finset (Site L)) (r d : ℝ) (m : ℕ) (i : Fin m × Site L) : Site L → ℝ :=
  back Z r (peer d (width d i.1) (r*width d i.1)) i.2

theorem peer_away (hd : 0 < d) (h t τ : ℝ) (k : Site L) :
    peer d τ t k * innerCut L d h k = 0 := by
  by_cases hk : τ/2 ≤ |s k.2| ∧ |s k.2| ≤ 16*τ
  · rw [show peer d τ t k = outerCut L d t k by simp [peer,outerCut,cut,mate,hk],
      mul_comm,apart_cut hd]
  simp [peer,cut,mate,hk]

theorem away (hd : 0 < d) (h : ℝ) (Z : Finset (Site L)) (r : ℝ) (m : ℕ)
    (i : Fin m × Site L) (k : Site L) :
    register Z r d m i k * innerCut L d h k = 0 := by
  rw [register,back,div_mul_eq_mul_div,mul_assoc,peer_away hd,mul_zero,zero_div]

theorem peer_sq (hd : 0 < d) (r : ℝ) (m : ℕ) (k : Site L) :
    ∑ i : Fin m, (peer d (width d i) (r*width d i) k)^2 ≤ 3 := by
  let S := univ.filter (fun i : Fin m => mate d (width d i) k ≠ 0)
  rw [←sum_subset (subset_univ S) (by
    intro i _ hi
    have hz : mate d (width d i) k = 0 := by simpa [S] using hi
    simp [peer,cut,hz])]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_).trans ?_
  · have he := UnitMask.cut (mate_unit (L:=L) d (width d i)) (S:=shell L (r*width d i)) k
    exact (pow_le_pow_left₀ he.1 he.2 2).trans_eq (one_pow _)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast overlap hd m k

theorem register_mass (hψ : State .hard N ψ) (hz : Admissible r Z)
    (hd : 0 < d) (m : ℕ) :
    ∑ i, Spectral.mass ψ (register Z r d m i) ≤ 90000000*N := by
  have he := sum_mass_le ψ (fun i : Fin m => peer d (width d i) (r*width d i))
    (S:=univ) (fun i k hk => (hk (mem_univ _)).elim) (peer_sq hd r m)
  rw [Spectral.occ,mode_mass hψ] at he
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (s:=(univ : Finset (Fin m))) fun i _ => back_mass hz ψ (peer d (width d i) (r*width d i))).trans ?_
  rw [←mul_sum]
  linarith only [he,Nat.cast_nonneg (α:=ℝ) N]

end Fan
end Moat
