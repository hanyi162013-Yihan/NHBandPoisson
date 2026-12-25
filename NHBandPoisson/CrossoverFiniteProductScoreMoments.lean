module

public import NHBandPoisson.CrossoverFiniteProductVariation
public import NHBandPoisson.CrossoverSignedWeakMoments
public import NHBandPoisson.GinibreAngularMixedCubicLp

/-! A continuous score of polynomial growth on a fixed independent
block has convergent means under total variation and higher-moment bounds. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

theorem memLp_and_integral_sq_finiteProduct_of_powBound
    {J X : Type*} [Fintype J] [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {d : ℕ} (hd : 0<d) {A D : ℝ}
    (hA : 0≤A) (hD : 0≤D) (hLp : MemLp id (2*(d:ℝ≥0∞)) μ)
    (hMom : eLpNorm id (2*(d:ℝ≥0∞)) μ≤ENNReal.ofReal A)
    (F : (J→X)→ℝ) (hF : Measurable F) (hGrowth : ∀ x,‖F x‖≤D*∑ j,‖x j‖^d) :
    let P := Measure.pi (fun _ : J ↦ μ)
    MemLp F 2 P ∧ (∫ x,(F x)^2 ∂P)≤(D*(Fintype.card J:ℝ)*A^d)^2 := by
  intro P
  have hEval (j : J) : MeasurePreserving (fun x : J→X ↦ x j) P μ := measurePreserving_eval _ j
  let U (j : J) (x : J→X) := ‖x j‖^d
  have hU (j : J) : eLpNorm (U j) 2 P≤ENNReal.ofReal (A^d) := by
    have hEvalLp := hLp.comp_measurePreserving (hEval j)
    have hReal := eLpNorm_norm_rpow (p:=2) (fun x : J→X ↦ x j) hEvalLp.aestronglyMeasurable
      (Nat.cast_pos.mpr hd : 0<(d:ℝ))
    rw [ENNReal.ofReal_natCast] at hReal
    have hPow : eLpNorm (U j) 2 P=(eLpNorm (fun x : J→X ↦ x j) (2*(d:ℝ≥0∞)) P)^d := by
      simpa only [U,Real.rpow_natCast,ENNReal.rpow_natCast] using hReal
    have hEvalNorm : eLpNorm (fun x : J→X ↦ x j) (2*(d:ℝ≥0∞)) P = eLpNorm id (2*(d:ℝ≥0∞)) μ :=
      eLpNorm_comp_measurePreserving hLp.aestronglyMeasurable (hEval j)
    rw [hPow,hEvalNorm,ENNReal.ofReal_pow hA]
    exact pow_le_pow_left' hMom _
  have hSum : eLpNorm (∑ j,U j) 2 P≤ENNReal.ofReal ((Fintype.card J:ℝ)*A^d) := by
    refine (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞)≤2)).trans ?_
    calc
      _ ≤ ∑ _j : J,ENNReal.ofReal (A^d) := Finset.sum_le_sum fun j _ ↦ hU j
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg hA _)]; simp [nsmul_eq_mul]
  apply ginibreMemLp_two_and_integral_sq_le hF.aestronglyMeasurable (by positivity)
  refine (eLpNorm_mono_ae_real hF.aestronglyMeasurable (ae_of_all _ hGrowth)).trans ?_
  have hEq : (fun x : J→X ↦ D*∑ j,‖x j‖^d)=D • ∑ j,U j := by
    funext x
    simp only [U,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [hEq,eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hD]
  exact (mul_le_mul' le_rfl hSum).trans_eq (by rw [← ENNReal.ofReal_mul hD]; congr 1; ring)

theorem tendsto_integral_finiteProductScore_of_tvDist {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (m : ℕ)
    (μ : ℕ→Measure X) (ν : Measure X) [∀ n,IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (hTV : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0))
    {d : ℕ} (hd : 0<d) {A D : ℝ} (hA : 0≤A) (hD : 0≤D)
    (hMom : ∀ᶠ n in atTop,MemLp id (2*(d:ℝ≥0∞)) (μ n) ∧
      eLpNorm id (2*(d:ℝ≥0∞)) (μ n)≤ENNReal.ofReal A)
    (hNu : MemLp id (2*(d:ℝ≥0∞)) ν)
    (F : (Fin m→X)→ℝ) (hF : Continuous F) (hGrowth : ∀ x,‖F x‖≤D*∑ j,‖x j‖^d) :
    Tendsto (fun n ↦ ∫ x,F x ∂Measure.pi (fun _ : Fin m ↦ μ n)) atTop
      (𝓝 (∫ x,F x ∂Measure.pi (fun _ : Fin m ↦ ν))) := by
  let P (n : ℕ) : ProbabilityMeasure (Fin m→X) := ⟨Measure.pi (fun _ : Fin m ↦ μ n),inferInstance⟩
  let Q : ProbabilityMeasure (Fin m→X) := ⟨Measure.pi (fun _ : Fin m ↦ ν),inferInstance⟩
  have hWeak : Tendsto P atTop (𝓝 Q) := by
    have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P (fun _ ↦ Q)
      (fun _ ↦ id) (fun _ ↦ measurable_id) (tendsto_tvDist_pi_fin_of_tvDist μ ν hTV m)
      (tendsto_const_nhds (x:=Q.map id))
    have hId (R : ProbabilityMeasure (Fin m→X)) : R.map id=R :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hId] using h
  have hQ : Integrable F (Q:Measure (Fin m→X)) := by
    let B := (eLpNorm id (2*(d:ℝ≥0∞)) ν).toReal
    have hB : eLpNorm id (2*(d:ℝ≥0∞)) ν≤ENNReal.ofReal B := by
      rw [ENNReal.ofReal_toReal hNu.eLpNorm_ne_top]
    exact (memLp_and_integral_sq_finiteProduct_of_powBound ν hd ENNReal.toReal_nonneg hD hNu hB
      F hF.measurable hGrowth).1.integrable (by norm_num)
  refine tendsto_integral_signed_of_weakProbability_of_square_bound hWeak hF hQ (B:=(D*(m:ℝ)*A^d)^2) ?_
  filter_upwards [hMom] with n hn
  change MemLp F 2 (Measure.pi (fun _ : Fin m ↦ μ n)) ∧
    (∫ x,(F x)^2 ∂Measure.pi (fun _ : Fin m ↦ μ n))≤(D*(m:ℝ)*A^d)^2
  simpa only [Fintype.card_fin] using
    memLp_and_integral_sq_finiteProduct_of_powBound (μ n) hd hA hD hn.1 hn.2 F hF.measurable hGrowth

end NHBandPoisson
