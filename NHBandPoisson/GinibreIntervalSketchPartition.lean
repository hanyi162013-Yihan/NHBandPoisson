module

public import NHBandPoisson.GinibreIntervalSupportLipschitz

/-! Splitting an interval into disjoint pieces bounds its normalized
linear readout by the sum of the projected rows weighted by square
roots of the piece lengths. -/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace NHBandPoisson

variable {I U V T : Type*} [Fintype I] [DecidableEq I] [Fintype U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "H" => EuclideanSpace ℝ U
local notation "E" => EuclideanSpace ℝ (I × U)

omit [Fintype I] [Fintype U] [FiniteDimensional ℝ V] in
theorem ginibreIntervalSketch_biUnion (B : I → V →L[ℝ] H)
    (v : V) (s : Finset T) (J : T → Finset I) (hJ : (s:Set T).PairwiseDisjoint J) :
    ginibreIntervalSketch B (s.biUnion J) v = ∑ j∈s, ginibreIntervalSketch B (J j) v := by
  classical
  ext i
  let P := EuclideanSpace.proj (𝕜:=ℝ) i
  change _ = P _
  rw [map_sum]
  by_cases hi : i.1∈s.biUnion J
  · obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [P,ginibreIntervalSketch_apply,hi,hij]
    · intro k hk hne
      have hK : i.1∉J k := fun h ↦ Finset.disjoint_left.mp (hJ hk hj hne) h hij
      simp [P,ginibreIntervalSketch_apply,hK]
  · rw [Finset.sum_eq_zero]
    · simp [ginibreIntervalSketch_apply,hi]
    · intro j hj
      have hJ' : i.1∉J j := fun h ↦ hi (Finset.mem_biUnion.mpr ⟨j,hj,h⟩)
      simp [P,ginibreIntervalSketch_apply,hJ']

theorem abs_inner_ginibreIntervalNormalizedSketch_le_sum
    (B : I → V →L[ℝ] H) (v : V) (s : Finset T) (J : T → Finset I)
    (hJ : (s:Set T).PairwiseDisjoint J) (x : E) :
    |⟪x, ginibreIntervalNormalizedSketch B (s.biUnion J) v⟫_ℝ|≤
      ∑ j∈s, Real.sqrt ((J j).card:ℝ)*‖ginibreIntervalProjection B (J j) x‖ := by
  let D := (ginibreIntervalMaximumWeight B (s.biUnion J) v:ℝ)
  have hD : 0≤D := (ginibreIntervalMaximumWeight B _ v).coe_nonneg
  have hT : 0≤∑ j∈s, Real.sqrt ((J j).card:ℝ)*‖ginibreIntervalProjection B (J j) x‖ :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  by_cases hd : D=0
  · unfold ginibreIntervalNormalizedSketch
    change |⟪x, D⁻¹ • ginibreIntervalSketch B _ v⟫_ℝ|≤_
    simpa only [hd,inv_zero,zero_smul,inner_zero_right,abs_zero] using hT
  · unfold ginibreIntervalNormalizedSketch
    change |⟪x, D⁻¹ • ginibreIntervalSketch B _ v⟫_ℝ|≤_
    rw [real_inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr hD),
      ginibreIntervalSketch_biUnion B v s J hJ,inner_sum,← div_eq_inv_mul]
    apply (div_le_iff₀ (lt_of_le_of_ne hD (Ne.symm hd))).mpr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hSub : J j⊆s.biUnion J := fun i hi ↦ Finset.mem_biUnion.mpr ⟨j,hj,hi⟩
    have hW : (ginibreIntervalMaximumWeight B (J j) v:ℝ)≤D := by
      exact_mod_cast ginibreIntervalMaximumWeight_mono B hSub v
    have h := abs_inner_ginibreIntervalSketch_le B (J j) x v
    rw [mul_comm ‖ginibreIntervalProjection B (J j) x‖] at h
    exact h.trans (mul_le_mul_of_nonneg_left hW (by positivity))

omit [FiniteDimensional ℝ V] in
theorem ginibreLinearSupport_disjointIntervals_le
    (B : I → V →L[ℝ] H) (J : Set (Finset I)) (j : ℕ) (x : E) {C : ℝ}
    (hC : 0≤C)
    (hBound : ∀ a∈J, ∀ v, |⟪x, ginibreIntervalNormalizedSketch B a v⟫_ℝ|≤C) :
    ginibreLinearSupport (ginibreDisjointIntervalVectors B J j) x≤j*C := by
  apply csSup_le ((ginibreDisjointIntervalVectors_nonempty B J j).image _)
  rintro _ ⟨z,⟨s,v,hCard,hMem,_hs,rfl⟩,rfl⟩
  change ⟪x, ∑ a∈s, ginibreIntervalNormalizedSketch B a (v a)⟫_ℝ≤_
  rw [inner_sum]
  calc
    _ ≤ ∑ a∈s, C := Finset.sum_le_sum fun a ha ↦ (le_abs_self _).trans (hBound a (hMem a ha) (v a))
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hC

end NHBandPoisson
