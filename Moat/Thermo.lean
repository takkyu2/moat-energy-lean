module

public import Spec
public import Moat.Tile
public import Moat.Density
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The canonical thermodynamic limit at every density between zero and one
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace


theorem tendsto_volume : Tendsto volume atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem volume_ne (L : ℕ) [NeZero L] : volume L ≠ 0 := (volume_pos L).ne'

theorem floor_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun K => density K ⌊a * volume K⌋₊) atTop (𝓝 a) := by
  have ht := tendsto_nat_floor_div_atTop.comp (tendsto_volume.const_mul_atTop ha)
  simpa only [one_mul] using ((ht.mul_const a).congr' (f₂ :=
    fun K => density K ⌊a * volume K⌋₊) (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
    have : NeZero K := ⟨hK.ne'⟩
    simp only [Function.comp_apply, density]
    have hv := volume_ne K
    field_simp))

theorem grid_ratio (L : ℕ) [NeZero L] :
    Tendsto (fun K => density K ((K/L)^2)) atTop (𝓝 (1 / volume L)) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have h : Tendsto (fun K : ℕ => (↑(K / L) : ℝ) / K) atTop (𝓝 (1 / L)) := by
    have h0 : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun K : ℕ => 1/(L : ℝ) - 1 / (K : ℝ)) atTop (𝓝 (1 / L)) from
        by simpa using ((tendsto_const_nhds (x := 1/(L : ℝ))).sub h0))
      tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
      have he : (K : ℝ) ≤ (L : ℝ) * ↑(K/L) + L := by
        exact_mod_cast (by have := Nat.div_add_mod K L; have := Nat.mod_lt K (NeZero.pos L)
                           omega : K ≤ L * (K/L) + L)
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      field_simp
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
      rw [div_le_div_iff₀ (by exact_mod_cast hK) hL,one_mul]
      exact_mod_cast Nat.div_mul_le_self K L
  simpa only [density,volume,div_pow,one_pow,Nat.cast_pow] using h.pow 2

/-- A limiting amount of area to fill with small tori, expressed as the
number of copies per target site. -/
def copies (L : ℕ) (α : ℝ) (K : ℕ) := ⌊(α / volume L) * volume K⌋₊

theorem copies_ratio {α : ℝ} (hα : 0 < α) (L : ℕ) [NeZero L] :
    Tendsto (fun K => density K (copies L α K)) atTop (𝓝 (α / volume L)) :=
  floor_ratio (div_pos hα (volume_pos L))

theorem copies_fit {α : ℝ} (hα : 0 < α) (hα' : α < 1) (L : ℕ) [NeZero L] :
    ∀ᶠ K in atTop, copies L α K ≤ (K/L)^2 := by
  filter_upwards [(copies_ratio hα L).eventually_lt (grid_ratio L)
    (div_lt_div_of_pos_right hα' (volume_pos L)), eventually_gt_atTop (0 : ℕ)] with K h hK
  have : NeZero K := ⟨hK.ne'⟩
  have he := (div_lt_div_iff_of_pos_right (volume_pos K)).mp h
  exact_mod_cast he.le

theorem particles_le {L N : ℕ} [NeZero L] (h : density L N ≤ 1) : N ≤ L^2 := by
  rw [density, div_le_iff₀ (volume_pos L), one_mul, volume] at h
  exact_mod_cast h

theorem eventual_small {L N : ℕ → ℕ} {n : ℝ} (hn : n < 1)
    (hL : Tendsto L atTop atTop)
    (hN : Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n)) :
    ∀ᶠ j in atTop, 0 < L j ∧ N j ≤ (L j)^2 := by
  filter_upwards [hL.eventually (eventually_gt_atTop 0), hN.eventually_lt_const hn] with j h hj
  have : NeZero (L j) := ⟨h.ne'⟩
  exact ⟨h,particles_le hj.le⟩

/-- An actual subsequential limit at prescribed density. -/
def Reached (u : Repulsion) (n a : ℝ) : Prop :=
  ∃ L N : ℕ → ℕ, Tendsto L atTop atTop ∧
    Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n) ∧
    Tendsto (fun j => box u (L j) (N j)) atTop (𝓝 a)

theorem boxes_bounded {L N : ℕ → ℕ} {n : ℝ} (u : Repulsion) (hn : n < 1)
    (hL : Tendsto L atTop atTop)
    (hN : Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n)) :
    ∀ᶠ j in atTop, box u (L j) (N j) ∈ Set.Icc (0 : ℝ) 9 := by
  filter_upwards [eventual_small hn hL hN, hN.eventually_lt_const hn] with j hj h
  exact ⟨box_nonneg .., (box_le_nine u _ _ hj.2).trans (by linarith)⟩

theorem exists_reached (u : Repulsion) (n : ℝ) (hn : 0 < n) (hn' : n < 1) :
    ∃ a, Reached u n a := by
  obtain ⟨a, _, σ, hσ, ha⟩ :=
    isCompact_Icc.tendsto_subseq' (boxes_bounded u hn' tendsto_id (floor_ratio hn)).frequently
  exact ⟨a, σ, fun j => ⌊n * volume (σ j)⌋₊, hσ.tendsto_atTop,
    (floor_ratio hn).comp hσ.tendsto_atTop, ha⟩

theorem pack_ineq {K L N M p : ℕ} [NeZero K] [NeZero L] (u : Repulsion)
    (hsmall : N ≤ L^2) (hpack : p ≤ (K / L)^2)
    (hleft : density K p * N < density K M)
    (hright : density K M + density K p * volume L < 1 + density K p * N) :
    box u K M ≤ density K p * (ground u L N + 100 * (N : ℝ) / L) +
        9 * (density K M - density K p * N) := by
  have hv := volume_pos K
  have hn : p * N ≤ M := by
    unfold density at hleft
    rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hv] at hleft
    exact_mod_cast hleft.le
  have hr : M + p * L^2 ≤ K^2 + p*N := by
    unfold density at hright
    field_simp at hright
    unfold volume at hright
    exact_mod_cast hright.le
  rw [box_val]
  apply (div_le_div_of_nonneg_right (pack_ground u _ _ _ _ _ hsmall hpack hn hr) hv.le).trans
  unfold density
  apply le_of_eq
  ring

theorem Reached.compare_box {u : Repulsion} {n a α : ℝ}
    (h : Reached u n a) {L N : ℕ} [NeZero L] (hsmall : N ≤ L^2)
    (hα : 0 < α) (hα' : α < 1)
    (hleft : α * density L N < n)
    (hright : n + α < 1 + α * density L N) :
    a ≤ α * (box u L N + 100 * density L N / L) + 9 * (n - α * density L N) := by
  obtain ⟨K,M,hK,hM,ha⟩ := h
  have hp := (copies_ratio hα L).comp hK
  have hn := hp.mul_const (N : ℝ)
  have he : α / volume L * N = α * density L N := by unfold density; ring
  rw [he] at hn
  have hv := hp.mul_const (volume L)
  rw [div_mul_cancel₀ _ (volume_ne L)] at hv
  have ht := (hp.mul_const (ground u L N + 100 * (N : ℝ) / L)).add
    ((hM.sub hn).const_mul 9)
  have hg : α / volume L * (ground u L N + 100 * (N : ℝ) / L) =
      α * (box u L N + 100 * density L N / L) := by
    rw [box_val,density]
    ring
  rw [hg] at ht
  refine le_of_tendsto_of_tendsto ha ht ?_
  filter_upwards [hK.eventually (eventually_gt_atTop 0),
    hK.eventually (copies_fit hα hα' L),
    hn.eventually_lt hM hleft,
    (hM.add hv).eventually_lt (tendsto_const_nhds.add hn) hright] with j hk hj hl hr
  have : NeZero (K j) := ⟨hk.ne'⟩
  exact pack_ineq u hsmall hj hl hr

/-- Comparison by using a fraction α of a second density. Both room
inequalities are strict before any infinite-volume limit is taken. -/
theorem Reached.compare {u : Repulsion} {n m a b α : ℝ}
    (ha : Reached u n a) (hb : Reached u m b) (hm : m < 1)
    (hα : 0 < α) (hα' : α < 1)
    (hl : α * m < n) (hr : n + α < 1 + α * m) :
    a ≤ α * b + 9 * (n - α * m) := by
  obtain ⟨K,M,hK,hM,hb⟩ := hb
  have hk : Tendsto (fun i => (K i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have he := ((hM.const_mul 100).div_atTop hk)
  have hn := hM.const_mul α
  have ht := ((hb.add he).const_mul α).add ((tendsto_const_nhds (x := n) |>.sub hn).const_mul 9)
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventual_small hm hK hM, hn.eventually_lt_const hl,
    hn.eventually_const_lt (show n + α - 1 < α * m by linarith)] with i hi h₁ h₂
  have : NeZero (K i) := ⟨hi.1.ne'⟩
  exact ha.compare_box hi.2 hα hα' h₁ (by linarith)

theorem Reached.le {u : Repulsion} {n a b : ℝ}
    (ha : Reached u n a) (hb : Reached u n b) (hn : 0 < n) (hn' : n < 1) :
    a ≤ b := by
  have hi : Tendsto (fun α : ℝ => α) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hi.mul_const b).add
    (((tendsto_const_nhds (x := n)).sub (hi.mul_const n)).const_mul 9)
  rw [one_mul,one_mul,sub_self,mul_zero,add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [hi.eventually_const_lt zero_lt_one, self_mem_nhdsWithin] with α hα hle
  have hα' : α < 1 := hle
  exact ha.compare hb hn' hα hα' (by nlinarith) (by nlinarith)

theorem Reached.bulk {u : Repulsion} {n a : ℝ} (ha : Reached u n a)
    (hn : 0 < n) (hn' : n < 1) : Spec.Bulk u n a := by
  intro K M hK hM
  rw [tendsto_nhds]
  intro s hs hsa
  change ∀ᶠ i in atTop, box u (K i) (M i) ∈ s
  by_contra! h
  have he : ∃ᶠ i in atTop, box u (K i) (M i) ∈ Set.Icc (0 : ℝ) 9 ∩ sᶜ :=
    (h.and_eventually (boxes_bounded u hn' hK hM)).mono fun _ hi => ⟨hi.2,hi.1⟩
  obtain ⟨b, hb, σ, hσ, he⟩ :=
    (isCompact_Icc.inter_right hs.isClosed_compl).tendsto_subseq' he
  have hh : Reached u n b :=
    ⟨K ∘ σ,M ∘ σ,hK.comp hσ.tendsto_atTop,hM.comp hσ.tendsto_atTop,he⟩
  have heq := le_antisymm (ha.le hh hn hn') (hh.le ha hn hn')
  exact hb.2 (heq ▸ hsa)

theorem Spec.Bulk.unique {u : Repulsion} {n a b : ℝ} (ha : Spec.Bulk u n a)
    (hb : Spec.Bulk u n b) (hn : 0 < n) : a = b :=
  tendsto_nhds_unique (ha id _ tendsto_id (floor_ratio hn)) (hb id _ tendsto_id (floor_ratio hn))

theorem thermo : Spec.Thermodynamic := by
  intro u n hn hn'
  obtain ⟨a,ha⟩ := exists_reached u n hn hn'
  exact ⟨a, ha.bulk hn hn',fun _ h => Spec.Bulk.unique h (ha.bulk hn hn') hn⟩

section Bulk
variable {n : ℝ} {γ : ℝ}

theorem reduced_bulk (u : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    Spec.Bulk u n (reduced u n) := by
  obtain ⟨a,ha,_⟩ := thermo u n hn hn'
  have he : reduced u n = a := (ha id _ tendsto_id (floor_ratio hn)).limUnder_eq
  rwa [he]

theorem reached_reduced (u : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    Reached u n (reduced u n) :=
  ⟨id, _, tendsto_id, floor_ratio hn, reduced_bulk u hn hn' id _ tendsto_id (floor_ratio hn)⟩

theorem physical_bulk (γ : ℝ) (u : Repulsion) (hn : 0 < n) (hn' : n < 1)
    (L N : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hN : Tendsto (fun j => density (L j) (N j)) atTop (𝓝 n)) :
    Tendsto (fun j => γ * box u (L j) (N j)) atTop (𝓝 (energy γ u n)) :=
  (reduced_bulk u hn hn' L N hL hN).const_mul γ

theorem reduced_nonneg (u : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    0 ≤ reduced u n :=
  ge_of_tendsto (reduced_bulk u hn hn' id _ tendsto_id (floor_ratio hn))
    (Eventually.of_forall fun _ => box_nonneg _ _ _)

theorem reduced_le_nine (u : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    reduced u n ≤ 9 * n := by
  refine le_of_tendsto_of_tendsto (reduced_bulk u hn hn' id _ tendsto_id (floor_ratio hn))
    ((floor_ratio hn).const_mul 9) ?_
  filter_upwards [eventual_small hn' tendsto_id (floor_ratio hn)] with j hj
  exact box_le_nine _ _ _ hj.2

theorem reduced_le_hard (u : Repulsion) (hn : 0 < n) (hn' : n < 1) :
    reduced u n ≤ reduced .hard n := by
  refine le_of_tendsto_of_tendsto (reduced_bulk u hn hn' id _ tendsto_id (floor_ratio hn))
    (reduced_bulk .hard hn hn' id _ tendsto_id (floor_ratio hn)) ?_
  filter_upwards [eventual_small hn' tendsto_id (floor_ratio hn)] with j hj
  have : NeZero j := ⟨hj.1.ne'⟩
  simp only [id_eq, box_val]
  exact div_le_div_of_nonneg_right (ground_le_hard _ _ _ hj.2) (volume_pos _).le

theorem reduced_mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (hn : 0 < n) (hn' : n < 1) : reduced (.finite a ha) n ≤ reduced (.finite b hb) n := by
  refine le_of_tendsto_of_tendsto (reduced_bulk _ hn hn' id _ tendsto_id (floor_ratio hn))
    (reduced_bulk _ hn hn' id _ tendsto_id (floor_ratio hn)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have : NeZero j := ⟨hj.ne'⟩
  simp only [id_eq, box_val]
  exact div_le_div_of_nonneg_right (ground_mono a b ha hb hab _ _) (volume_pos _).le

/-- Dilution with vacuum costs no energy in the thermodynamic limit. -/
theorem reduced_dilute (u : Repulsion) {m : ℝ} (hn : 0 < n) (hnm : n < m) (hm : m < 1) :
    reduced u n ≤ n / m * reduced u m := by
  have hm0 := hn.trans hnm
  have hnm' : n / m < 1 := (div_lt_one hm0).mpr hnm
  have hi : Tendsto id (𝓝[<] (n/m)) (𝓝 (n/m)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hi.mul_const (reduced u m)).add
    ((tendsto_const_nhds (x := n) |>.sub (hi.mul_const m)).const_mul 9)
  rw [div_mul_cancel₀ _ hm0.ne',sub_self,mul_zero,add_zero] at ht
  have ht' := (tendsto_const_nhds (x := n)).add hi
  have ht'' := (tendsto_const_nhds (x := (1 : ℝ))).add (hi.mul_const m)
  refine ge_of_tendsto ht ?_
  filter_upwards [hi.eventually_const_lt (div_pos hn hm0),self_mem_nhdsWithin,
    ht'.eventually_lt ht'' (by rw [div_mul_cancel₀ _ hm0.ne']; linarith)] with α hα hl hr
  have hα' : α < n/m := hl
  exact (reached_reduced u hn (hnm.trans hm)).compare (reached_reduced u hm0 hm) hm
    hα (hα'.trans hnm') ((lt_div_iff₀ hm0).mp hα') hr
end Bulk

end Moat
