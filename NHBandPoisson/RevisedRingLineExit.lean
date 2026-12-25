module

public import NHBandPoisson.RevisedRingIncrementExit
public import NHBandPoisson.LemmaTwoThree
public import NHBandPoisson.PoissonDirectionRingMargin

/-! Passage from the periodic increment integral to the pointwise
right eigenline law. In particular (C.1) holds simultaneously on
every bond and every vertex with a common exceptional probability. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedRing

variable {m k W : ℕ} {z : ℂ} {δ : ℝ}

/-- A relative bound on the unnormalized increment integral gives the
same probability bound for the actual right eigenline at each bulk point. -/
theorem right_increment_event_of_profile (hk : 4 ≤ k+1) (hz : ‖z‖ ≤ 1)
    {S : Set (RingIncrements (k+1))} (hS : MeasurableSet S) {p : ℝ≥0∞}
    (h : (∫⁻ y in S, ringProfileWeight m k z y ∂pinnedIncrementMeasure k) ≤
      p * ∫⁻ y, ringProfileWeight m k z y ∂pinnedIncrementMeasure k) :
    rightPointwiseEigenlineKernel (m+1) k z
      {P | pinnedIncrementEquiv k (markedLogMassProfile P) ∈ S} ≤ p := by
  let e := pinnedIncrementEquiv k
  have he : MeasurePreserving e (volume : Measure (Fin k → ℝ)) (pinnedIncrementMeasure k) :=
    ⟨e.continuous.measurable,rfl⟩
  have hT := he.measurable hS
  have hZ : densityPartition volume (logProfileWeightWidth (m+1) k) z ≠ 0 :=
    (pinnedProfilePartition_pos_allSpectral (m+1) k hk z).ne'
  change rightPointwiseEigenlineKernel (m+1) k z (markedLogMassProfile ⁻¹' (e ⁻¹' S)) ≤ p
  rw [← Measure.map_apply measurable_markedLogMassProfile hT,
    map_rightPointwiseEigenlineKernel_markedLogMassProfile _ _ hk z hz,pinnedLogProfileLaw,
    normalizedDensityMeasure,ite_eq_right hZ,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hT,
    ENNReal.inv_mul_le_iff hZ (pinnedProfilePartition_ne_top (m+1) k hk z)]
  change (∫⁻ x in e ⁻¹' S, logProfileWeight m k (z,x)) ≤
    (∫⁻ x : Fin k → ℝ, logProfileWeight m k (z,x)) * p
  have hG := measurable_ringProfileWeight m k z
  have hm : Measurable (fun x ↦ ringProfileWeight m k z (e x)) := hG.comp he.measurable
  simp_rw [logProfileWeight_eq_ringProfileWeight]
  rw [lintegral_const_mul _ hm,lintegral_const_mul _ hm,
    he.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding _ S,he.lintegral_comp hG,
    mul_assoc,mul_comm _ p]
  exact mul_le_mul' le_rfl h

theorem marked_increment_eq (P : BandMatrix W (k+1)) (i : Fin (k+1)) :
    (pinnedIncrementEquiv k (markedLogMassProfile P)).val i =
      Real.log (markedBlockMass P (i+1)) - Real.log (markedBlockMass P i) := by
  have he (b : Fin (k+1)) : pinnedRealProfile (markedLogMassProfile P) b =
      Real.log (markedBlockMass P b) - Real.log (markedBlockMass P 0) := by
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · rw [pinnedRealProfile_at_zero,sub_self]
    · rw [pinnedRealProfile_succ]; rfl
  rw [pinnedIncrementEquiv_val,logMassIncrements,finRotate_apply,he,he]
  ring

/-- The probability that at least one cyclic log mass increment exceeds
the prescribed threshold, uniformly for 4 ≤ k+1 ≤ W². -/
theorem right_eigenline_increment_exit (hδ : 0 < δ) (hδ' : δ < 1) (K : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W = m+2 → 4 ≤ k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z ∈ bulk δ,
      rightPointwiseEigenlineKernel (m+1) k z
        {P | ∃ i, C*columnEta W <
          |Real.log (markedBlockMass P (i+1)) - Real.log (markedBlockMass P i)|} ≤
      ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨C,hC,h⟩ := exists_tilted_increment_exit hδ hδ' K
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with W hW m k hm hk hn z hz
  have hz' : ‖z‖^2 ≤ 1-δ := hz
  have hz₁ : ‖z‖ ≤ 1 := by nlinarith only [norm_nonneg z,hδ,hz']
  have he : {P : BandMatrix (m+2) (k+1) | ∃ i, C*columnEta W <
      |Real.log (markedBlockMass P (i+1)) - Real.log (markedBlockMass P i)|} =
      {P | pinnedIncrementEquiv k (markedLogMassProfile P) ∈
        (incrementCube (k+1) (C*columnEta W))ᶜ} := by
    ext P
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,incrementCube,marked_increment_eq]
    push Not
    rfl
  rw [he]
  refine right_increment_event_of_profile hk hz₁ (measurableSet_incrementCube _ _).compl
    (le_trans (lintegral_mono fun y ↦ ?_) (hW m k hm hk hn z hz))
  exact le_mul_of_one_le_left (by positivity) (ENNReal.one_le_ofReal.mpr
    (Real.one_le_exp_iff.mpr (norm_nonneg _)))

/-- The same increment window enforces a uniform positive margin at
all vertices on a ring. -/
theorem margin_of_increment_cube {n : ℕ} {q η : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hq : q ≤ 1-δ) (hη : η ≤ δ/2)
    {y : RingIncrements n} (hy : y ∈ incrementCube n η) (i : Fin n) :
    δ/2 ≤ 1-3*q / DirectionRing.ratio y.val i := by
  let D := DirectionRing.ratio y.val i
  have hD : 0 < D := neighborhoodRatio_pos _ _
  have hD' : 3-δ ≤ D := by
    unfold D DirectionRing.ratio neighborhoodRatio
    linarith only [hη,(abs_le.mp (hy i)).1,(abs_le.mp (hy ((finRotate n).symm i))).2,
      Real.add_one_le_exp (-(y.val ((finRotate n).symm i))),Real.add_one_le_exp (y.val i)]
  rw [le_sub_comm,div_le_iff₀ hD]
  exact (show 3*q ≤ (1-δ/2)*(3-δ) by nlinarith only [hδ,hq,sq_nonneg δ]).trans
    (mul_le_mul_of_nonneg_left hD' (by linarith only [hδ']))

/-- Both estimates of (C.1) for the periodic right eigenline, including
positivity of all the block masses used in the logarithms. -/
theorem right_eigenline_regularity (hδ : 0 < δ) (hδ' : δ < 1) (K : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ m k : ℕ, W = m+2 → 4 ≤ k+1 →
      ((k+1:ℕ):ℝ) ≤ (W:ℝ)^2 → ∀ z ∈ bulk δ,
      rightPointwiseEigenlineKernel (m+1) k z
        {P | ¬∀ i, 0 < markedBlockMass P i ∧
          |Real.log (markedBlockMass P (i+1)) - Real.log (markedBlockMass P i)| ≤
            C*columnEta W ∧
          δ/2 ≤ 1-3*‖z‖^2 / DirectionRing.ratio
            (pinnedIncrementEquiv k (markedLogMassProfile P)).val i} ≤
      ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨C,hC,h⟩ := right_eigenline_increment_exit hδ hδ' K
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto (fun W ↦ C*columnEta W) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_columnEta.const_mul C
  filter_upwards [h,hlim.eventually (gt_mem_nhds (half_pos hδ))] with W hW hη m k hm hk hn z hz
  refine (measure_mono_ae ?_).trans (hW m k hm hk hn z hz)
  filter_upwards [ae_rightPointwiseEigenlineKernel_blockMass_pos (m+1) k hk z] with P hp hbad
  by_contra hfail
  simp only [not_exists,not_lt] at hfail
  have hy : pinnedIncrementEquiv k (markedLogMassProfile P) ∈
      incrementCube (k+1) (C*columnEta W) := fun i ↦ by rw [marked_increment_eq]; exact hfail i
  exact hbad fun i ↦ ⟨hp i,hfail i,margin_of_increment_cube hδ hδ' hz hη.le hy i⟩

end NHBandPoisson.RevisedRing
