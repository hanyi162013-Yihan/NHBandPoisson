module

public import NHBandPoisson.UnitIntervalGeneralizedInverse

/-! The quantile is measurable from dyadic evaluations of a monotone
profile. A continuous approximation to the scaled discrepancy gives
a deterministic bound on the inverse discrepancy. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem measurable_unitIntervalGeneralizedInverse_of_dyadic_eval_at
    {Ω : Type*} [MeasurableSpace Ω] {F : Ω → unitInterval → unitInterval}
    (hF : ∀ p, Monotone (F p)) (hM : ∀ m i, Measurable (fun p ↦ F p (unitDyadicGrid m i)))
    {u : Ω → unitInterval} (hu : Measurable u) :
    Measurable (fun p ↦ unitIntervalGeneralizedInverse (F p) (u p)) := by
  let Q (p : Ω) := unitIntervalGeneralizedInverse (F p) (u p)
  have hQ : Measurable (fun p ↦ (Q p:ℝ)) := by
    apply measurable_of_Iio
    intro a
    by_cases ha : 1 < a
    · have he : (fun p ↦ (Q p:ℝ)) ⁻¹' Iio a = univ := by
        ext p
        exact iff_true_intro ((Q p).2.2.trans_lt ha)
      rw [he]
      exact MeasurableSet.univ
    · by_cases ha₀ : 0 ≤ a
      · let b : unitInterval := ⟨a,ha₀,le_of_not_gt ha⟩
        let E (m : ℕ) (i : Fin (2^m+1)) := {p | u p ≤ F p (unitDyadicGrid m i) ∧ unitDyadicGrid m i < b}
        have he : (fun p ↦ (Q p:ℝ)) ⁻¹' Iio a = ⋃ m, ⋃ i, E m i := by
          ext p
          simp only [mem_preimage,mem_Iio,mem_iUnion,E,mem_ofPred_eq]
          constructor
          · intro hp
            have hp' : Q p < b := hp
            obtain ⟨t,hQt,ht⟩ := exists_between hp'
            obtain ⟨m,hm⟩ := ((tendsto_unitDyadicLower t).eventually (lt_mem_nhds hQt)).exists
            exact ⟨m,unitDyadicIndex m t,level_le_of_unitIntervalGeneralizedInverse_lt (hF p) hm,
              (unitDyadicLower_le m t).trans_lt ht⟩
          · rintro ⟨m,i,hu,hb⟩
            exact (unitIntervalGeneralizedInverse_le hu).trans_lt hb
        rw [he]
        refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun i ↦ ?_
        by_cases hi : unitDyadicGrid m i < b
        · simpa only [E,hi,and_true] using measurableSet_le hu (hM m i)
        · simp [E,hi]
      · have he : (fun p ↦ (Q p:ℝ)) ⁻¹' Iio a = ∅ := by
          ext p
          exact iff_false_intro fun h ↦ ha₀ ((Q p).2.1.trans (mem_Iio.mp h).le)
        rw [he]
        exact MeasurableSet.empty
  exact hQ.subtype_mk

theorem measurable_unitIntervalGeneralizedInverse_of_dyadic_eval
    {Ω : Type*} [MeasurableSpace Ω] {F : Ω → unitInterval → unitInterval}
    (hF : ∀ p, Monotone (F p)) (hM : ∀ m i, Measurable (fun p ↦ F p (unitDyadicGrid m i)))
    (u : unitInterval) : Measurable (fun p ↦ unitIntervalGeneralizedInverse (F p) u) :=
  measurable_unitIntervalGeneralizedInverse_of_dyadic_eval_at hF hM (measurable_const (a:=u))

theorem abs_scaled_unitIntervalGeneralizedInverse_add_path_apply_le
    {F : unitInterval → unitInterval} (hF : Monotone F) {f : C(unitInterval, ℝ)}
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (h : ∀ t : unitInterval, |r*((F t:ℝ)-(t:ℝ))-f t| ≤ ε) (u : unitInterval) :
    |r*((unitIntervalGeneralizedInverse F u:ℝ)-(u:ℝ))+f (unitIntervalGeneralizedInverse F u)| ≤ ε := by
  let q := unitIntervalGeneralizedInverse F u
  let G (t : unitInterval) := r*((t:ℝ)-(u:ℝ))+f t
  have hG : Continuous G := (continuous_subtype_val.sub continuous_const).const_mul r |>.add f.continuous
  change |G q| ≤ ε
  apply abs_le.mpr
  constructor
  · by_cases hq : q = 1
    · rw [hq]
      change -ε ≤ r*((1:ℝ)-(u:ℝ))+f 1
      rw [h₁,add_zero]
      exact (neg_nonpos.mpr hε).trans (mul_nonneg hr (sub_nonneg.mpr u.2.2))
    · have hq' : q < (1:unitInterval) := lt_of_le_of_ne q.2.2 hq
      have : (𝓝[>] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,hq'⟩
      have hT : Tendsto G (𝓝[>] q) (𝓝 (G q)) := (hG.tendsto q).mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hT
      filter_upwards [self_mem_nhdsWithin] with t (ht : q < t)
      have hu : (u:ℝ) ≤ (F t:ℝ) := level_le_of_unitIntervalGeneralizedInverse_lt hF ht
      have hs := mul_le_mul_of_nonneg_left hu hr
      have hE := (abs_le.mp (h t)).2
      unfold G
      linarith
  · by_cases hq : q = 0
    · rw [hq]
      change r*((0:ℝ)-(u:ℝ))+f 0 ≤ ε
      rw [h₀,add_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr u.2.1)).trans hε
    · have hq' : (0:unitInterval) < q := lt_of_le_of_ne q.2.1 (Ne.symm hq)
      have : (𝓝[<] q).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hq'⟩
      have hT : Tendsto G (𝓝[<] q) (𝓝 (G q)) := (hG.tendsto q).mono_left nhdsWithin_le_nhds
      apply le_of_tendsto hT
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < q)
      have hu : (F t:ℝ) ≤ (u:ℝ) := (lt_level_of_lt_unitIntervalGeneralizedInverse ht).le
      have hs := mul_le_mul_of_nonneg_left hu hr
      have hE := (abs_le.mp (h t)).1
      unfold G
      linarith

theorem abs_scaled_unitIntervalGeneralizedInverse_add_path_le
    {F : unitInterval → unitInterval} (hF : Monotone F) {f : C(unitInterval, ℝ)}
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) {r ε δ : ℝ} (hr : 0 < r) (hε : 0 ≤ ε)
    (h : ∀ t : unitInterval, |r*((F t:ℝ)-(t:ℝ))-f t| ≤ ε)
    (hModulus : ∀ s t : unitInterval, |(s:ℝ)-(t:ℝ)| ≤ (‖f‖+ε)/r → |f s-f t| ≤ δ)
    (u : unitInterval) :
    |r*((unitIntervalGeneralizedInverse F u:ℝ)-(u:ℝ))+f u| ≤ ε+δ := by
  let q := unitIntervalGeneralizedInverse F u
  have hDist : |(q:ℝ)-(u:ℝ)| ≤ (‖f‖+ε)/r := by
    apply abs_unitIntervalGeneralizedInverse_sub_le_of_abs_sub_le hF _ u
    intro t
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm,← abs_of_nonneg hr.le,← abs_mul]
    have ht : |f t| ≤ ‖f‖ := f.norm_coe_le_norm t
    have he := abs_add_le (r*((F t:ℝ)-(t:ℝ))-f t) (f t)
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add (h t) ht) |>.trans_eq (add_comm _ _)
  have hBase := abs_scaled_unitIntervalGeneralizedInverse_add_path_apply_le hF h₀ h₁ hr.le hε h u
  have he : r*((q:ℝ)-(u:ℝ))+f u = (r*((q:ℝ)-(u:ℝ))+f q)+(f u-f q) := by ring
  change |r*((q:ℝ)-(u:ℝ))+f u| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add hBase ?_)
  rw [abs_sub_comm]
  exact hModulus q u hDist

end NHBandPoisson
