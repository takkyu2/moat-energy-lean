module

public import Moat.Thermo

/-! # Exact canonicalization of a finite ensemble of block states
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace


variable {L K : ℕ} [NeZero L] [NeZero K] {u : Repulsion}
    {I : Type} [Fintype I] {n : I → ℕ} {φ : I → Wave (Site L)}

theorem indexed_area (e : I ↪ Grid K L) :
    (⋃ i ∈ (univ : Finset I), block (e i)).ncard = Fintype.card I * L^2 := by
  have he : (⋃ i ∈ (univ : Finset I), block (e i)) =
      ⋃ j ∈ (univ.image e), block j := by ext; simp
  rw [he,tile_area,card_image_of_injective _ e.injective,card_univ]

theorem pack_each (h : ∀ i, State u (n i) (φ i)) {M : ℕ}
    (hc : Fintype.card I ≤ (K / L)^2) (hn : ∑ i, n i ≤ M)
    (hr : M + Fintype.card I * L^2 ≤ K^2 + ∑ i, n i) :
    ground u K M ≤ (∑ i, (form u (φ i) + 100 * (n i : ℝ) / L)) +
      9 * (M - (↑(∑ i, n i) : ℝ)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Grid K L)
    (by simpa [Grid,sq] using hc)
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => block (e i)) := by
    intro i _ j _ hij
    exact tile_disjoint univ (mem_univ _) (mem_univ _) (e.injective.ne hij)
  have ht := Trial.assemble univ (fun i => block (e i)) n
    (fun i => form u (φ i) + 100 * (n i : ℝ) / L)
    (by simpa using hd) (fun i _ => trial_on_block (h i) (e i))
  exact ht.topUp hn (by rwa [indexed_area])

def charge (p n : I → ℕ) := ∑ i, p i * n i

def shiftedCost (u : Repulsion) (n : I → ℕ) (φ : I → Wave (Site L)) (i : I) :=
  form u (φ i) + 100 * (n i : ℝ) / L

theorem pack_mixed (h : ∀ i, State u (n i) (φ i)) {M : ℕ}
    (p : I → ℕ) (hc : ∑ i, p i ≤ (K / L)^2) (hn : charge p n ≤ M)
    (hr : M + (∑ i, p i) * L^2 ≤ K^2 + charge p n) :
    ground u K M ≤ (∑ i, (p i : ℝ) * shiftedCost u n φ i) +
      9 * (M - (charge p n : ℝ)) := by
  let J := Σ i : I, Fin (p i)
  have he : Fintype.card J = ∑ i, p i := by simp [J,Fintype.card_sigma]
  have hn' : ∑ j : J, n j.1 = charge p n := by
    simp [J,charge,Fintype.sum_sigma]
  have hp := pack_each (K := K) (M := M) (n := fun j : J => n j.1) (φ := fun j => φ j.1)
    (fun j => h j.1) (by rwa [he]) (by rwa [hn']) (by rwa [hn',he])
  rw [hn'] at hp
  simpa only [J,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      shiftedCost] using hp

theorem pack_scaled (h : ∀ i, State u (n i) (φ i)) {M : ℕ}
    (p : I → ℕ) (hc : density K (∑ i, p i) < density K ((K / L)^2))
    (hn : density K (charge p n) < density K M)
    (hr : density K M + density K (∑ i, p i) * volume L < 1 + density K (charge p n)) :
    box u K M ≤ (∑ i, density K (p i) * shiftedCost u n φ i) +
      9 * (density K M - density K (charge p n)) := by
  have hv := volume_pos K
  have hc' : ∑ i, p i ≤ (K / L)^2 := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hv).mp hc).le
  have hn' : charge p n ≤ M := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hv).mp hn).le
  have hr' : M + (∑ i, p i) * L^2 ≤ K^2 + charge p n := by
    unfold density at hr
    field_simp at hr
    unfold volume at hr
    exact_mod_cast hr.le
  rw [box_val]
  refine (div_le_div_of_nonneg_right (pack_mixed h p hc' hn' hr') hv.le).trans ?_
  apply le_of_eq
  unfold density
  rw [add_div, sum_div]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

theorem mix_ratio {q : I → ℝ} (hq : ∀ i, 0 < q i) (A : I → ℝ) :
    Tendsto (fun K => ∑ i, density K (copies L (q i) K) * A i)
      atTop (𝓝 ((∑ i, q i * A i) / volume L)) := by
  rw [sum_div]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [mul_comm (q i), mul_div_assoc, mul_comm]
  exact (copies_ratio (hq i) L).mul_const _

theorem mix_bound (h : ∀ i, State u (n i) (φ i)) {q : I → ℝ}
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    {a m : ℝ} (ha : Reached u m a)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hl : α * ((∑ i, q i * n i) / volume L) < m)
    (hr : m + α < 1 + α * ((∑ i, q i * n i) / volume L)) :
    a ≤ α * ((∑ i, q i * shiftedCost u n φ i) / volume L) +
      9 * (m - α * ((∑ i, q i * n i) / volume L)) := by
  obtain ⟨K,M,hK,hM,ha⟩ := ha
  let p : ℕ → I → ℕ := fun k i => copies L (α * q i) k
  have aux (A : I → ℝ) :
      Tendsto (fun j => ∑ i, density (K j) (p (K j) i) * A i)
        atTop (𝓝 (α * ((∑ i, q i * A i) / volume L))) := by
    rw [← mul_div_assoc,mul_sum]
    simp_rw [← mul_assoc]
    exact (mix_ratio (L := L) (q := fun i => α * q i) (fun i => mul_pos hα (hq i)) A).comp hK
  have hcount : Tendsto (fun j => density (K j) (∑ i, p (K j) i)) atTop (𝓝 (α / volume L)) := by
    simpa only [mul_one, hs, density, Nat.cast_sum, sum_div, ← mul_div_assoc]
      using aux (fun _ => 1)
  have hnum : Tendsto (fun j => density (K j) (charge (p (K j)) n))
      atTop (𝓝 (α * ((∑ i, q i * n i) / volume L))) := by
    simpa only [charge, density,Nat.cast_sum,Nat.cast_mul,sum_div,div_mul_eq_mul_div] using
      aux (fun i => (n i : ℝ))
  have hvol := hcount.mul_const (volume L)
  rw [div_mul_cancel₀ _ (volume_ne L)] at hvol
  refine le_of_tendsto_of_tendsto ha
    ((aux (shiftedCost u n φ)).add ((hM.sub hnum).const_mul 9)) ?_
  filter_upwards [hK.eventually (eventually_gt_atTop 0),
    hcount.eventually_lt ((grid_ratio L).comp hK) (div_lt_div_of_pos_right hα' (volume_pos L)),
    hnum.eventually_lt hM hl, (hM.add hvol).eventually_lt (tendsto_const_nhds.add hnum) hr]
    with j hk hc hn hr'
  have : NeZero (K j) := ⟨hk.ne'⟩
  exact pack_scaled h (p (K j)) hc hn hr'

/-- Dilute the finite mixture to the desired *canonical* density. -/
theorem mix_exact (h : ∀ i, State u (n i) (φ i)) {q : I → ℝ}
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    {m : ℝ} (hm : 0 < m) (hm' : m < 1)
    (hle : m ≤ (∑ i, q i * n i) / volume L) :
    reduced u m ≤ ((∑ i, q i * form u (φ i)) / volume L) +
      100 * ((∑ i, q i * n i) / volume L) / L := by
  let a := (∑ i, q i * n i) / volume L
  let b := (∑ i, q i * shiftedCost u n φ i) / volume L
  have ha : 0 < a := hm.trans_le hle
  have hb : 0 ≤ b := by
    refine div_nonneg (sum_nonneg fun i _ => mul_nonneg (hq i).le ?_) (volume_pos L).le
    exact add_nonneg (form_nonneg _ _) (by positivity)
  have hmle : m / a ≤ 1 := (div_le_one ha).mpr hle
  have hi : Tendsto id (𝓝[<] (m / a)) (𝓝 (m / a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hi.mul_const b).add
    ((tendsto_const_nhds (x := m) |>.sub (hi.mul_const a)).const_mul 9)
  rw [div_mul_cancel₀ _ ha.ne',sub_self,mul_zero,add_zero] at ht
  have hbound : reduced u m ≤ m/a * b := by
    refine ge_of_tendsto ht ?_
    filter_upwards [hi.eventually_const_lt (div_pos hm ha),self_mem_nhdsWithin] with α hα hlt
    have hα' : α < m/a := hlt
    have hα1 := hα'.trans_le hmle
    apply mix_bound h hq hs (reached_reduced u hm hm') hα hα1 ((lt_div_iff₀ ha).mp hα')
    change m + α < 1 + α * a
    linarith [mul_le_mul_of_nonneg_left (show m ≤ a from hle) (show 0 ≤ α from hα.le), mul_pos (sub_pos.mpr hm') (sub_pos.mpr hα1)]
  refine hbound.trans ((mul_le_of_le_one_left hb hmle).trans_eq ?_)
  dsimp only [b,shiftedCost]
  simp_rw [mul_add, sum_add_distrib]
  simp only [← mul_div_assoc, show ∀ i, q i * (100 * ↑(n i)) = 100 * (q i * ↑(n i))
    from fun _ => by ring, ← sum_div, ← mul_sum]
  ring

end Moat
