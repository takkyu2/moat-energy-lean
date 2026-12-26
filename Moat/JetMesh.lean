module

public import Moat.SpanReach
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Signed increments rounded to the lattice torus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}


def pitch (L : ℕ) := 2*π/L

theorem pitch_pos (L : ℕ) [NeZero L] : 0 < pitch L := by
  have : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold pitch
  positivity

theorem pitch_le (L : ℕ) : pitch L ≤ 8/L :=
  div_le_div_of_nonneg_right (by linarith only [pi_le_four]) (Nat.cast_nonneg _)

def Travel (x : ZMod L) (u : ℝ) : Prop :=
  ∃ n : ℕ, (n:ℝ)*pitch L ≤ 1 ∧
    ((x = n ∧ u = n*pitch L) ∨ (x = -n ∧ u = -(n*pitch L)))

omit [NeZero L] in
theorem Travel.neg (hx : Travel x u) : Travel (-x) (-u) := by
  obtain ⟨n,hn,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hx
  · exact ⟨n,hn,Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨n,hn,Or.inl ⟨neg_neg _,neg_neg _⟩⟩

theorem travel (L : ℕ) [NeZero L] (hu : |u| ≤ 1) :
    ∃ x : ZMod L, ∃ v : ℝ, Travel x v ∧ |v| ≤ |u| ∧ |v-u| ≤ 8/L := by
  have hp := pitch_pos L
  let n := ⌊|u|/pitch L⌋₊
  let v := (n:ℝ)*pitch L
  have hv : v ≤ |u| := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hv' : |u| ≤ v + 8/L := by
    have hs := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (|u|/pitch L))
    unfold v n
    linarith only [hs,pitch_le L]
  have hv₀ : 0 ≤ v := by unfold v;positivity
  have ht : Travel (n:ZMod L) v := ⟨n,hv.trans hu,Or.inl ⟨rfl,rfl⟩⟩
  rcases le_total 0 u with h|h
  · refine ⟨_,_,ht,(abs_of_nonneg hv₀).trans_le hv,?_⟩
    rw [abs_of_nonneg h] at hv hv'
    rw [abs_of_nonpos (by linarith : v-u ≤ 0)]
    linarith
  refine ⟨_,_,ht.neg,by rwa [abs_neg,abs_of_nonneg hv₀],?_⟩
  rw [abs_of_nonpos h] at hv hv'
  rw [abs_of_nonneg (by linarith : 0 ≤ -v-u)]
  linarith

theorem small_trig (hu : |u| ≤ 1) : |sin u-u| ≤ u^2 ∧ |cos u-1| ≤ u^2 := by
  have h₁ := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide : 2 ≤ 5)
  have h₂ := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide : 2 ≤ 4)
  have h₃ := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide : 2 ≤ 3)
  rw [sq_abs] at h₁ h₂ h₃
  constructor
  · refine (abs_sub_le _ (u-u^3/6) _).trans ?_
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [sin_bound hu,h₁,h₃,sq_nonneg u]
  refine (abs_sub_le _ (1-u^2/2) _).trans ?_
  rw [sub_right_comm (1:ℝ),sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ u^2/2)]
  linarith only [cos_bound hu,h₂,sq_nonneg u]

theorem Travel.trig (hx : Travel x u) :
    |u| ≤ 1 ∧ c x = cos u ∧ s x = sin u := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨n,hn,he⟩ := hx
  have hp := pitch_pos L
  have hl : n < L := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [pitch,←mul_div_assoc,div_le_iff₀ hL] at hn
    nlinarith only [hn,Nat.cast_nonneg (α:=ℝ) n,pi_gt_three,hL]
  have ha : angle (n:ZMod L) = (n:ℝ)*pitch L := by
    rw [angle,ZMod.val_natCast_of_lt hl,pitch]
    ring
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [c,s,ha,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*pitch L),hn]
  rw [(invert _).1,(invert _).2,cos_neg,sin_neg,abs_neg]
  simp [c,s,ha,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*pitch L),hn]

theorem Travel.taylor (hx : Travel x u) (y : ZMod L) :
    |c (y+x)-c y+s y*u| ≤ 2*u^2 := by
  obtain ⟨hu,hc,hs⟩ := hx.trig
  obtain ⟨h₁,h₂⟩ := small_trig hu
  rw [c_sum,hc,hs,
    show c y*cos u-s y*sin u-c y+s y*u = c y*(cos u-1)-s y*(sin u-u) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (c_range _)).trans h₂)
    ((mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans h₁)

theorem Travel.step (hx : Travel x u) (y : ZMod L) :
    stepDist (y+x) y ≤ 4*|u| := by
  obtain ⟨hu,hc,hs⟩ := hx.trig
  have he : |c x-1| ≤ |u| := by
    rw [hc]
    exact (small_trig hu).2.trans ((sq_abs u).symm.trans_le
      (pow_le_of_le_one (abs_nonneg _) hu (by norm_num)))
  have hv : |s x| ≤ |u| := by rw [hs];exact Real.abs_sin_le_abs
  have h₁ (z : ℝ) (hz : |z| ≤ 1) : |z*(c x-1)| ≤ |u| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans he
  have h₂ (z : ℝ) (hz : |z| ≤ 1) : |z*s x| ≤ |u| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hv
  rw [stepDist,c_sum,(trig_sum y x).2,
    show c y*c x-s y*s x-c y = c y*(c x-1)-s y*s x by ring,
    show c y*s x+s y*c x-s y = s y*(c x-1)+c y*s x by ring]
  refine (add_le_add (abs_sub ..) (abs_add_le ..)).trans ?_
  linarith only [h₁ _ (c_range y),h₂ _ (s_range y),h₁ _ (s_range y),h₂ _ (c_range y)]

def G (k : Site L) := c k.1+c k.2-1

omit [NeZero L] in
theorem abs_G (k : Site L) : |G k| = height k := rfl

theorem taylor (k : Site L) (hx : Travel z.1 u) (hy : Travel z.2 v) :
    |G (k+z)-G k+s k.1*u+s k.2*v| ≤ 2*u^2+2*v^2 := by
  rw [show G (k+z)-G k+s k.1*u+s k.2*v =
    (c (k.1+z.1)-c k.1+s k.1*u) + (c (k.2+z.2)-c k.2+s k.2*v) by
      simp only [G,Prod.fst_add,Prod.snd_add];ring]
  exact (abs_add_le ..).trans (add_le_add (hx.taylor _) (hy.taylor _))

end Jet
end Moat
