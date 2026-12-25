module

public import NHBandPoisson.PoissonColumnArcPropagation

/-! The source term in the argument following (6.9). For each graph
the full source window consists of the columns on which the source
row is active. The row moment bound therefore handles the ambient
window directly, including a periodic seam or a physical end. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L : ℕ}

theorem measurable_poissonArcMass (Q : Fin L → Fin L → Prop) [DecidableRel Q]
    (i : Site W L) (a : Fin L) (w : ℂ) : Measurable (poissonArcMass Q i a w) :=
  (((continuous_poissonColumn (fun j : PoissonArcIndex W Q a ↦ j.val) i).measurable.comp
    (measurable_shiftedBandMatrix_inverse_joint.comp
      (measurable_id.prodMk measurable_const))).norm).div_const _

theorem poissonArcMass_nonneg (Q : Fin L → Fin L → Prop) [DecidableRel Q]
    (i : Site W L) (a : Fin L) (w : ℂ) (X : BandMatrix W L) :
    0 ≤ poissonArcMass Q i a w X :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

def poissonArcSites (W : ℕ) (Q : Fin L → Fin L → Prop) [DecidableRel Q] (a : Fin L) :
    Finset (Site W L) :=
  Finset.univ.map (Function.Embedding.subtype (fun j : Site W L ↦ Q a j.1))

theorem poissonArcMass_sq (Q : Fin L → Fin L → Prop) [DecidableRel Q]
    (i : Site W L) (a : Fin L) (w : ℂ) (X : BandMatrix W L) :
    poissonArcMass Q i a w X ^ 2 =
      restrictedMass (poissonArcSites W Q a) ((shiftedBandMatrix X w)⁻¹.col i) / W := by
  rw [poissonArcMass,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.norm_sq_eq,
    restrictedMass,poissonArcSites,Finset.sum_map]
  rfl

private theorem arc_mass_moment_of_active (hw : 0 < W)
    (Q : Fin L → Fin L → Prop) [DecidableRel Q] (i : Site W L) (w : ℂ)
    (μ : Measure (BandMatrix W L)) {q : ℝ}
    (h : (∫⁻ X, ENNReal.ofReal
      (restrictedMass (poissonArcSites W Q i.1) ((shiftedBandMatrix X w)⁻¹.col i) ^ q) ∂μ) ≤
      ENNReal.ofReal ((1 + (1-q)⁻¹) * (3 * (W:ℝ)) ^ q)) :
    (∫⁻ X, ENNReal.ofReal (poissonArcMass Q i i.1 w X ^ (2*q)) ∂μ) ≤
      ENNReal.ofReal ((1 + (1-q)⁻¹) * (3:ℝ)^q) := by
  let c := ((W:ℝ)^q)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have he (X : BandMatrix W L) :
      ENNReal.ofReal (poissonArcMass Q i i.1 w X ^ (2*q)) =
        ENNReal.ofReal c * ENNReal.ofReal
          (restrictedMass (poissonArcSites W Q i.1) ((shiftedBandMatrix X w)⁻¹.col i) ^ q) := by
    rw [Real.rpow_mul (poissonArcMass_nonneg _ _ _ _ _),Real.rpow_two,poissonArcMass_sq,
      Real.div_rpow (restrictedMass_nonneg _ _) (Nat.cast_nonneg _),
      div_eq_inv_mul,ENNReal.ofReal_mul hc]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg _)]
  congr 1
  unfold c
  have hp : 0 < (W:ℝ)^q := by positivity
  field_simp

/-- The full range of finite fractional moments, uniform in the
spectral parameter and the number of blocks on either graph. -/
theorem poisson_arc_source_rpow (hw : 0 < W) (i : Site W L) (w : ℂ)
    {q : ℝ} (hq₀ : 0 < q) (hq : q < 1) :
    (∫⁻ X, ENNReal.ofReal (poissonArcMass OpenAdjacent i i.1 w X ^ (2*q))
      ∂openMatrixLaw W L) ≤ ENNReal.ofReal ((1 + (1-q)⁻¹) * (3:ℝ)^q) ∧
    (∫⁻ X, ENNReal.ofReal (poissonArcMass Adjacent i i.1 w X ^ (2*q))
      ∂matrixLaw W L) ≤ ENNReal.ofReal ((1 + (1-q)⁻¹) * (3:ℝ)^q) := by
  constructor
  · refine arc_mass_moment_of_active hw _ _ _ _
      (lintegral_openResolventColumn_active_le hw _ _ _ ?_ hq₀ hq)
    intro j hj
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    exact v.property
  · refine arc_mass_moment_of_active hw _ _ _ _
      (lintegral_ringResolventColumn_active_le hw _ _ _ ?_ hq₀ hq)
    intro j hj
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    exact v.property

/-- The exponent used with Hölder's inequality after (6.9). -/
theorem poisson_arc_source_moment (hw : 0 < W) (i : Site W L) (w : ℂ) :
    (∫⁻ X, ENNReal.ofReal (poissonArcMass OpenAdjacent i i.1 w X ^ (3/2:ℝ))
      ∂openMatrixLaw W L) ≤ ENNReal.ofReal revisedCoreMoment ∧
    (∫⁻ X, ENNReal.ofReal (poissonArcMass Adjacent i i.1 w X ^ (3/2:ℝ))
      ∂matrixLaw W L) ≤ ENNReal.ofReal revisedCoreMoment := by
  simpa only [show (2:ℝ)*(3/4) = 3/2 by norm_num,
    show (1:ℝ)+(1-3/4)⁻¹ = 5 by norm_num,revisedCoreMoment] using
    poisson_arc_source_rpow hw i w (q:=3/4) (by norm_num) (by norm_num)


theorem poisson_arc_source_mean (hw : 0 < W) (i : Site W L) (w : ℂ) :
    (Integrable (poissonArcMass OpenAdjacent i i.1 w) (openMatrixLaw W L) ∧
      (∫ X, poissonArcMass OpenAdjacent i i.1 w X ∂openMatrixLaw W L) ≤ 3 * Real.sqrt 3) ∧
    (Integrable (poissonArcMass Adjacent i i.1 w) (matrixLaw W L) ∧
      (∫ X, poissonArcMass Adjacent i i.1 w X ∂matrixLaw W L) ≤ 3 * Real.sqrt 3) := by
  have h := poisson_arc_source_rpow hw i w (q:=1/2) (by norm_num) (by norm_num)
  simp only [show (2:ℝ)*(1/2) = 1 by norm_num,Real.rpow_one,
    show (1:ℝ)+(1-1/2)⁻¹ = 3 by norm_num,← Real.sqrt_eq_rpow] at h
  have aux (Q : Fin L → Fin L → Prop) [DecidableRel Q] (μ : Measure (BandMatrix W L))
      (hm : (∫⁻ X, ENNReal.ofReal (poissonArcMass Q i i.1 w X) ∂μ) ≤
        ENNReal.ofReal (3 * Real.sqrt 3)) :
      Integrable (poissonArcMass Q i i.1 w) μ ∧
        (∫ X, poissonArcMass Q i i.1 w X ∂μ) ≤ 3 * Real.sqrt 3 := by
    have h0 := ae_of_all μ (poissonArcMass_nonneg Q i i.1 w)
    have hi : Integrable (poissonArcMass Q i i.1 w) μ :=
      ⟨(measurable_poissonArcMass _ _ _ _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal h0).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
    exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((ofReal_integral_eq_lintegral_ofReal hi h0).trans_le hm)⟩
  exact ⟨aux _ _ h.1,aux _ _ h.2⟩

theorem poisson_arc_source_tail (hw : 0 < W) (i : Site W L) (w : ℂ) {t : ℝ} (ht : 0 < t) :
    openMatrixLaw W L {X | t ≤ poissonArcMass OpenAdjacent i i.1 w X} ≤
      ENNReal.ofReal (revisedCoreMoment / t^(3/2:ℝ)) ∧
    matrixLaw W L {X | t ≤ poissonArcMass Adjacent i i.1 w X} ≤
      ENNReal.ofReal (revisedCoreMoment / t^(3/2:ℝ)) := by
  have h := poisson_arc_source_moment hw i w
  have aux (Q : Fin L → Fin L → Prop) [DecidableRel Q] (μ : Measure (BandMatrix W L))
      (hm : (∫⁻ X, ENNReal.ofReal (poissonArcMass Q i i.1 w X ^ (3/2:ℝ)) ∂μ) ≤
        ENNReal.ofReal revisedCoreMoment) :
      μ {X | t ≤ poissonArcMass Q i i.1 w X} ≤ ENNReal.ofReal (revisedCoreMoment / t^(3/2:ℝ)) := by
    have hf := ((measurable_poissonArcMass Q i i.1 w).pow_const (3/2:ℝ)).ennreal_ofReal
    refine (measure_mono ?_).trans (revisedCore_markov μ _ hf.aemeasurable (by positivity) hm)
    intro X hX
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le hX (by norm_num))
  exact ⟨aux _ _ h.1,aux _ _ h.2⟩

end NHBandPoisson
