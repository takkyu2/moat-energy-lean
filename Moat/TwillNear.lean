module

public import Moat.TwillWeight
public import Moat.AxialMesh
public import Moat.Strip

/-! # The positive spatial kernel stays large on reciprocal rectangles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twill

open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {x y z k p q : Site L} {a b t d u r : ℝ}

open Moat.Cloud Moat.Pane
variable {Z : Finset (Site L)} {v : Site L}

theorem along (k v : Site L) (n : ℕ) :
    ‖phase k (n • v)-1‖ ≤ (n:ℝ)*‖phase k v-1‖ := by
  induction n with
  | zero => simp [phase,AddChar.map_zero_eq_one]
  | succ n ih =>
    rw [succ_nsmul,phase_add,Nat.cast_succ,
      show phase k (n • v)*phase k v-1 =
        phase k (n • v)*(phase k v-1)+(phase k (n • v)-1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,phase_norm,one_mul]
    linarith only [ih]

theorem tiny (hr : 0 < r) (hr' : r ≤ 1) (hv : v ∈ part L r) :
    ‖phase v (ex L)-1‖ ≤ r/4 ∧ ‖phase v (ey L)-1‖ ≤ r/4 := by
  have hs := (segment_size (L:=L) (by positivity : 0 < r/4) (by linarith)).2
  have h (m : ZMod L) (hm : m ∈ segment L (r/4)) :
      ‖ZMod.stdAddChar m-1‖ ≤ r/4 :=
    (HC.phase_lipschitz m).trans ((le_abs_self _).trans (hs _ hm))
  simpa only [phase,ex,ey,mul_one,mul_zero,zero_add,add_zero] using
    And.intro (h _ (mem_product.mp hv).1) (h _ (mem_product.mp hv).2)

theorem near (hr : 0 < r) (hr' : r ≤ 1) (hk : k ∈ part L r)
    (hv : v ∈ part L (1/(r*L))) : ‖phase k v-1‖ ≤ 1/2 := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hh (x : ZMod L) (hx : x ∈ segment L (1/(r*L)/4)) :
      ∃ m : ℕ, (m:ℝ)*(r/4) ≤ 1/4 ∧ (m:ZMod L) = x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    have he := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_lt_succ (mem_range.mp hm))
      |>.trans (Nat.floor_le (by positivity))
    refine ⟨m,(mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ r/4)).trans ?_,rfl⟩
    field_simp
    <;> norm_num
  obtain ⟨m,hm,hm'⟩ := hh _ (mem_product.mp hv).1
  obtain ⟨n,hn,hn'⟩ := hh _ (mem_product.mp hv).2
  have hv' : v = m • ex L + n • ey L := by
    ext <;> simp [ex,ey,nsmul_eq_mul,hm',hn']
  obtain ⟨h₁,h₂⟩ := tiny hr hr' hk
  rw [hv',phase_add,show phase k (m • ex L)*phase k (n • ey L)-1 =
    (phase k (m • ex L)-1)*phase k (n • ey L)+(phase k (n • ey L)-1) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,phase_norm,mul_one]
  linarith only [(along k (ex L) m).trans ((mul_le_mul_of_nonneg_left h₁
    (Nat.cast_nonneg _)).trans hm),(along k (ey L) n).trans
    ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans hn)]

theorem near_all (hr : 0 < r) (hr' : r ≤ 1) (hk : k ∈ pieces L r)
    (hv : v ∈ part L (1/(r*L))) :
    ‖phase k v-1‖ ≤ 1/2 := by
  rcases mem_union.mp hk with h|h
  · exact near hr hr' h hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  rw [phase_comm,phase_neg,phase_comm v l,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj]
  exact near hr hr' hl hv

end Twill
end Moat
