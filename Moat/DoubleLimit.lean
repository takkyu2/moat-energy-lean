module

public import Moat.ContactSpec
public import Moat.Differences
public import Moat.Repulsion

/-! # The iterated asymptotic filter is nontrivial and preserves canonical limits
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

open Contour
namespace Contact

variable {n : ℝ} {u : Coupling}

theorem boxes_iff {α : Type} {l : Filter α} {b : α → Box} :
    Tendsto b l (boxes n) ↔ Tendsto (fun j => (b j).1.val) l atTop ∧
      Tendsto (fun j => density (b j).1.val (b j).2) l (𝓝 n) := by
  rw [boxes,tendsto_comap_iff,tendsto_prod_iff'];rfl

def upperBoxes (n : ℝ) (j : ℕ) : Box := (⟨j+1,j.succ_pos⟩,Crush.above n (j+1))

theorem upper_tendsto (hn : 0 < n) : Tendsto (upperBoxes n) atTop (boxes n) :=
  boxes_iff.mpr ⟨tendsto_add_atTop_nat 1,(Crush.above_limit hn).comp (tendsto_add_atTop_nat 1)⟩

theorem boxes_neBot (hn : 0 < n) : (boxes n).NeBot := (upper_tendsto hn).neBot

theorem box_limit (v : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    Tendsto (fun b : Box => box v b.1.val b.2) (boxes n) (𝓝 (reduced v n)) := by
  have : (boxes n).IsCountablyGenerated := by unfold boxes;infer_instance
  rw [tendsto_iff_seq_tendsto]
  intro b hb
  obtain ⟨hl,hN⟩ := boxes_iff.mp hb
  exact reduced_bulk v hn hn' _ _ hl hN

theorem eventually_iff {P : Index → Prop} :
    (∀ᶠ p in dilute, P p) ↔ ∀ᶠ n in 𝓝[>] (0:ℝ), ∀ᶠ b in boxes n, P (n,b) := by
  simp only [dilute,eventually_bind,eventually_map]

theorem outer_iff {P : ℝ → Prop} :
    (∀ᶠ p in dilute, P p.1) ↔ ∀ᶠ n in 𝓝[>] (0:ℝ), P n := by
  rw [eventually_iff]
  constructor
  · intro h
    filter_upwards [h,self_mem_nhdsWithin] with n he hn
    have := boxes_neBot (n := n) hn
    exact he.exists.choose_spec
  · exact fun h => h.mono fun _ hp => Eventually.of_forall fun _ => hp

instance dilute_neBot : dilute.NeBot := by
  rw [neBot_iff,ne_eq,←eventually_false_iff_eq_bot,outer_iff (P := fun _ => False),
    eventually_false_iff_eq_bot]
  exact NeBot.ne inferInstance

instance familyExists (u : Coupling) : Nonempty (Family u) := by
  have aux (p : Index) : Nonempty (Ground u p.2) := by
    obtain ⟨ψ,h,k⟩ := exists_ground (rep u) p.2.1.val p.2.2 (by simp [rep])
    exact ⟨ψ,h,k⟩
  exact ⟨fun p => Classical.choice (aux p)⟩

theorem positive : ∀ᶠ p in dilute, 0 < scale p.1 :=
  outer_iff.mpr (Dilute.small.mono fun _ h =>
    div_pos (Dilute.scale_pos h.1 h.2.2) (zero_lt_one.trans h.2.2))

theorem outer_limit {f : ℝ → ℝ} {a : ℝ} :
    Tendsto (fun p : Index => f p.1) dilute (𝓝 a) ↔ Tendsto f (𝓝[>] 0) (𝓝 a) := by
  simp only [Metric.tendsto_nhds]
  exact forall_congr' fun ε => forall_congr' fun _ => outer_iff (P := fun x => dist (f x) a < ε)

/-- Errors may be large compared with the scale if n and L approach their limits
together. They vanish in the specified order, for *any* fixed scale function. -/
theorem box_error (v : Repulsion) (d : ℝ → ℝ) :
    Tendsto (fun p => (value v p - reduced v p.1) / d p.1) dilute (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_iff]
  filter_upwards [Dilute.small] with n hn
  have h := ((box_limit v hn.1 hn.2.1).sub_const (reduced v n)).div_const (d n)
  rw [sub_self,zero_div] at h
  exact Metric.tendsto_nhds.mp h ε hε

theorem boxes_to_bulk (u v : Repulsion) (a : ℝ) :
    Tendsto (gap u v) dilute (𝓝 a) ↔
    Tendsto (fun n => (reduced v n-reduced u n)/scale n) (𝓝[>] 0) (𝓝 a) := by
  rw [←outer_limit]
  have ht := (box_error v scale).sub (box_error u scale)
  rw [sub_self] at ht
  constructor
  · intro h
    have h' := h.sub ht
    rw [sub_zero] at h'
    exact h'.congr' (Eventually.of_forall fun p => by simp only [gap];ring)
  · intro h
    have h' := h.add ht
    rw [add_zero] at h'
    exact h'.congr' (Eventually.of_forall fun p => by simp only [gap];ring)

theorem gap_iff {γ : ℝ} (hγ : 0 < γ) (u v : Repulsion) :
    Tendsto (gap u v) dilute (𝓝 (contactD/2 * (u.inverse-v.inverse))) ↔ Spec.AF14 γ u v := by
  rw [boxes_to_bulk]
  simp only [Spec.AF14,energy,scale,←mul_sub,mul_div_assoc γ (diluteScale _) (ell _),mul_div_mul_left _ _ hγ.ne']

theorem gap_add (u v w : Repulsion) (p : Index) :
    gap u w p = gap u v p + gap v w p := by unfold gap;ring

theorem gap_neg (u v : Repulsion) (p : Index) :
    gap u v p = -gap v u p := by unfold gap;ring

end Contact
end Moat
