module

public import NHBandPoisson.CriticalRingCircleMassLaw

/-! Reflection of the ring preserves the physical block-mass law
and every averaged critical limit on continuous circle profiles. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

theorem adjacent_neg_iff {L : ℕ} [NeZero L] (a b : Fin L) :
    Adjacent (-a) (-b) ↔ Adjacent a b := by
  have h (c d : Fin L) : -c+1 = -d ↔ d+1 = c := by
    constructor
    · intro he
      calc
        d+1 = -(-d)+1 := by rw [neg_neg]
        _ = -(-c+1)+1 := by rw [he]
        _ = c := by abel
    · intro he
      calc
        -c+1 = -(d+1)+1 := by rw [he]
        _ = -d := by abel
  simp only [adjacent_iff_add_one,neg_inj,h]
  tauto

def ringBlockReflection (W L : ℕ) [NeZero L] : Site W L ≃ Site W L :=
  (Equiv.neg (Fin L)).prodCongr (Equiv.refl _)

theorem measurePreserving_ringBlockReflection (W L : ℕ) [NeZero L] :
    MeasurePreserving (fun A : BandMatrix W L ↦ A.submatrix (ringBlockReflection W L) (ringBlockReflection W L))
      (matrixLaw W L) (matrixLaw W L) :=
  ⟨(continuous_id.matrix_submatrix _ _).measurable,
    supportedBoxLaw_map_reindex (fun p ↦ Adjacent p.1.1 p.2.1) (ringBlockReflection W L)
      (fun i j ↦ adjacent_neg_iff i.1 j.1)⟩

def reflectBlockMassVector {L : ℕ} [NeZero L] (x : Fin L → ℝ) : Fin L → ℝ := fun b ↦ x (-b)

theorem measurable_reflectBlockMassVector (L : ℕ) [NeZero L] :
    Measurable (reflectBlockMassVector (L := L)) :=
  measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (-b)

theorem ringWindowPhysicalBlockMassProbability_map_reflect {W L : ℕ} [NeZero L]
    (left : Bool) {U : Set ℂ} (hU : MeasurableSet U) :
    (ringWindowPhysicalBlockMassProbability W L left U).map reflectBlockMassVector =
      ringWindowPhysicalBlockMassProbability W L left U := by
  unfold ringWindowPhysicalBlockMassProbability
  rw [ringWindowMarkProbability_map _ _ _ (measurable_scaledPhysicalBlockMass W L)
    (measurable_reflectBlockMassVector L)]
  let e := ringBlockReflection W L
  have he : reflectBlockMassVector ∘ scaledPhysicalBlockMass (W := W) =
      scaledPhysicalBlockMass ∘ (fun A : BandMatrix W L ↦ A.submatrix e e) := rfl
  rw [he]
  apply ProbabilityMeasure.toMeasure_injective
  change normalizeMeasureOr (Measure.dirac (0:Fin L → ℝ)) _ =
    normalizeMeasureOr (Measure.dirac (0:Fin L → ℝ)) _
  rw [ringWindowMarkIntensity_comp_reindex_eq e (measurePreserving_ringBlockReflection W L)
    left hU (measurable_scaledPhysicalBlockMass W L)]

theorem coe_blockCoordinate_neg {L : ℕ} [NeZero L] (b : Fin L) :
    (blockCoordinate (-b) : UnitAddCircle) = -(blockCoordinate b : UnitAddCircle) := by
  have h := coe_blockCoordinate_add b (-b)
  have h₀ : (blockCoordinate (0 : Fin L) : UnitAddCircle) = 0 := by simp [blockCoordinate]
  rw [add_neg_cancel,h₀] at h
  exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using h.symm)

theorem ringWindowScaledMassProbability_map_gridEval_reflect_eq {I : Type*} [Fintype I]
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hMass : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (j : I → Fin (k+1)) :
    let P := ringWindowScaledMassProbability (W := m+2) k left U
    P.map (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (-j i) : UnitAddCircle))) =
      P.map (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i) : UnitAddCircle))) := by
  intro P
  unfold P
  rw [ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hMass,
    ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hMass]
  let R := ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U
  let J (x : Fin (k+1) → ℝ) : I → ℝ := fun i ↦ x (j i)
  have hJ : Measurable J := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j i)
  change R.map (J ∘ reflectBlockMassVector) = R.map J
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [← Measure.map_map hJ (measurable_reflectBlockMassVector (k+1))]
  have he := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_reflect (W := m+2) (L := k+1) left hU)
  rw [ProbabilityMeasure.toMeasure_map] at he
  rw [he]

theorem ringWindowScaledMassProbability_weakLimit_circleEval_reflect
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) {I : Type*} [Fintype I] (u : I → UnitAddCircle) :
    R.map (ringPeriodicPathEvalFamily (fun i ↦ -u i)) = R.map (ringPeriodicPathEvalFamily u) := by
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  choose j hj using fun i ↦ exists_ringSiteTime_tendsto_circle L (fun _ ↦ Nat.succ_pos _) hL (u i)
  have hNeg (i : I) :
      Tendsto (fun n ↦ (blockCoordinate (-j i n) : UnitAddCircle)) atTop (𝓝 (-u i)) := by
    simpa only [coe_blockCoordinate_neg] using (hj i).neg
  have h₁ := tendsto_ringPeriodicPathEvalFamily_map (P := P) hWeak hNeg
  have h₂ := tendsto_ringPeriodicPathEvalFamily_map (P := P) hWeak hj
  have he : (fun n ↦ (P n).map
      (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (-j i n) : UnitAddCircle)))) =ᶠ[atTop]
      (fun n ↦ (P n).map (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i n) : UnitAddCircle)))) := by
    filter_upwards [hBulk,hCount] with n hn hPos
    exact ringWindowScaledMassProbability_map_gridEval_reflect_eq (m n) (k n) (hk n) left
      (hU n) hn hPos (fun i ↦ j i n)
  exact tendsto_nhds_unique (h₁.congr' he) h₂

def circleMassReflect (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℝ) :=
  f.comp ⟨fun x ↦ -x,continuous_neg⟩

theorem continuous_circleMassReflect : Continuous circleMassReflect := by
  apply (show LipschitzWith (1:ℝ≥0) circleMassReflect from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul]
  exact (ContinuousMap.dist_le dist_nonneg).mpr fun u ↦
    (ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist f g)) (-u)

theorem ringWindowScaledMassProbability_weakLimit_circleLaw_reflect
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) :
    ((R.map ringPeriodicPath).map circleMassReflect) = R.map ringPeriodicPath := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply measure_eq_of_finite_circle_evals
  intro I _ u
  let F (g : C(UnitAddCircle, ℝ)) (i : I) := g (u i)
  have hF : Measurable F := measurable_pi_iff.mpr fun _ ↦ ContinuousMap.measurable_eval _
  have hR := continuous_circleMassReflect.measurable
  have hP := continuous_ringPeriodicPath.measurable
  change (((R : Measure C(unitInterval, ℝ)).map ringPeriodicPath).map circleMassReflect).map F =
    ((R : Measure C(unitInterval, ℝ)).map ringPeriodicPath).map F
  rw [Measure.map_map hF hR,Measure.map_map (hF.comp hR) hP,Measure.map_map hF hP]
  exact congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_weakLimit_circleEval_reflect m k hk hK left U hU hBulk hCount hWeak u)

end NHBandPoisson
