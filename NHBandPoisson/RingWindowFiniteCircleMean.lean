module

public import NHBandPoisson.RingWindowFiniteCircleSymmetry
public import NHBandPoisson.CriticalRingExpectedFourierSpectrum

/-! Each lattice site has expected scaled mass one under the complete
finite profile law. Positivity and the exact grid normalization
bound every grid evaluation by the ring length. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem ae_ringWindowFiniteCircleMass_site_pos {W : ℕ}
    (k : ℕ) (left : Bool) (U : Set ℂ) (j : Fin (k+1)) :
    let P := (ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath
    ∀ᵐ f ∂(P : Measure Profile), 0 < f (blockCoordinate j:UnitAddCircle) := by
  intro P
  let R := ringWindowScaledMassProbability (W := W) k left U
  let t := quadraticRingSiteTime j
  let a := Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ))
  let G := ringScaledBlockMassPath (k+1) a
  have hG := (continuous_ringScaledBlockMassPath (Nat.succ_pos k) a).measurable
  have hPos : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), 0 < f t := by
    unfold R
    rw [ringWindowScaledMassProbability_eq_map,ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (f := G) hG.aemeasurable
      (measurableSet_lt measurable_const (continuous_eval_const t).measurable)).mpr
    exact ae_of_all _ fun f ↦ ringScaledBlockMassPath_pos (Nat.succ_pos k) a f t
  let D : Set Profile := {f | 0 < f (blockCoordinate j:UnitAddCircle)}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (continuous_eval_const _).measurable
  change ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)).map ringPeriodicPath, f ∈ D
  apply (ae_map_iff continuous_ringPeriodicPath.measurable.aemeasurable hD).mpr
  filter_upwards [hPos,ae_ringWindowScaledMassProbability_one_eq_zero (W := W) k left U] with f hf hLoop
  change 0 < ringPeriodicPathEval f (blockCoordinate j:UnitAddCircle)
  rw [ringPeriodicPathEval_at_site hLoop j]
  exact hf

theorem ae_ringWindowFiniteCircleMass_sum_eq_length {W : ℕ}
    (k : ℕ) (left : Bool) (U : Set ℂ) :
    let P := (ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath
    ∀ᵐ f ∂(P : Measure Profile), (∑ j : Fin (k+1), f (blockCoordinate j:UnitAddCircle)) = ((k+1:ℕ):ℝ) := by
  intro P
  let R := ringWindowScaledMassProbability (W := W) k left U
  let L := k+1
  let D : Set Profile := {f | (∑ j : Fin L, f (blockCoordinate j:UnitAddCircle)) = (L:ℝ)}
  have hD : MeasurableSet D := measurableSet_eq_fun
    (continuous_finsetSum _ fun _ _ ↦ continuous_eval_const _).measurable measurable_const
  change ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)).map ringPeriodicPath, f ∈ D
  apply (ae_map_iff continuous_ringPeriodicPath.measurable.aemeasurable hD).mpr
  filter_upwards [ae_ringWindowScaledMassProbability_gridMean_eq_one (W := W) k left U,
    ae_ringWindowScaledMassProbability_one_eq_zero (W := W) k left U] with f hMean hLoop
  change (∑ j : Fin L, ringPeriodicPathEval f (blockCoordinate j:UnitAddCircle)) = (L:ℝ)
  simp only [ringPeriodicPathEval_at_site hLoop]
  rw [ringPathSiteMean_apply,div_eq_iff (by positivity : (0:ℝ) < (k+1:ℕ)).ne',one_mul] at hMean
  exact hMean

theorem integrable_ringWindowFiniteCircleMass_site {W : ℕ}
    (k : ℕ) (left : Bool) (U : Set ℂ) (j : Fin (k+1)) :
    let P := (ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath
    Integrable (fun f : Profile ↦ f (blockCoordinate j:UnitAddCircle)) (P : Measure Profile) := by
  intro P
  let E (b : Fin (k+1)) (f : Profile) := f (blockCoordinate b:UnitAddCircle)
  have hPos : ∀ᵐ f ∂(P : Measure Profile), ∀ b : Fin (k+1), 0 < E b f :=
    ae_all_iff.mpr fun b ↦ ae_ringWindowFiniteCircleMass_site_pos (W := W) k left U b
  have hS := ae_ringWindowFiniteCircleMass_sum_eq_length (W := W) k left U
  refine Integrable.of_bound (continuous_eval_const _).aestronglyMeasurable ((k+1:ℕ):ℝ) ?_
  filter_upwards [hPos,hS] with f hf hg
  rw [Real.norm_of_nonneg (hf j).le,← hg]
  exact Finset.single_le_sum (f := fun b ↦ E b f) (fun b _ ↦ (hf b).le) (Finset.mem_univ j)

theorem integral_ringWindowFiniteCircleMass_site_eq_one
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (j : Fin (k+1)) :
    let P := (ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath
    (∫ f, f (blockCoordinate j:UnitAddCircle) ∂(P : Measure Profile)) = 1 := by
  intro P
  let L := k+1
  let μ := (P : Measure Profile)
  let E (b : Fin L) (f : Profile) := f (blockCoordinate b:UnitAddCircle)
  have hE (b : Fin L) : Measurable (E b) := (continuous_eval_const _).measurable
  have hI (b : Fin L) : Integrable (E b) μ := integrable_ringWindowFiniteCircleMass_site k left U b
  have hSame (b : Fin L) : (∫ f, E b f ∂μ) = ∫ f, E 0 f ∂μ := by
    let T := circleMassTranslate (blockCoordinate b:UnitAddCircle)
    have hT := (continuous_circleMassTranslate (blockCoordinate b:UnitAddCircle)).measurable
    have hS : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure
      (ringWindowFiniteCircleMassLaw_map_translate m k hk left hU hBulk hCount b)
    have hRead (f : Profile) : E 0 (T f) = E b f := by
      change f ((blockCoordinate (0:Fin L):UnitAddCircle)+(blockCoordinate b:UnitAddCircle)) = _
      rw [show (blockCoordinate (0:Fin L):UnitAddCircle) = 0 by simp [blockCoordinate],zero_add]
    simp_rw [← hRead]
    rw [← integral_map hT.aemeasurable (hE 0).aestronglyMeasurable,hS]
  have hSum : (∫ f, ∑ b : Fin L, E b f ∂μ) = (L:ℝ) := by
    have h := ae_ringWindowFiniteCircleMass_sum_eq_length (W := m+2) k left U
    rw [integral_congr_ae (show (fun f ↦ ∑ b : Fin L, E b f) =ᵐ[μ] fun _ ↦ (L:ℝ) from h)]
    simp
  rw [integral_finsetSum _ (fun b _ ↦ hI b)] at hSum
  simp_rw [hSame] at hSum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  change (∫ f, E j f ∂μ) = 1
  rw [hSame]
  apply mul_left_cancel₀ hL.ne'
  rwa [mul_one]

end NHBandPoisson
