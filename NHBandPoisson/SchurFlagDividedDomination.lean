module

public import NHBandPoisson.GaussianBlockPolarLaw
public import NHBandPoisson.SchurFlagComplementMomentBound
public import NHBandPoisson.SchurFlagFiniteFormula

/-! After Gaussian damping, finiteness of the divided Schur formula
reduces to a single Haar moment of the reciprocal block determinants. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem lintegral_gaussian_energy_ne_top (I : Type*) [Fintype I] (c : ℝ) (hc : 0 < c) :
    (∫⁻ v : I → ℂ, ENNReal.ofReal (Real.exp (-c*directionLengthSq v))) ≠ ⊤ := by
  let σ : ℝ≥0 := ⟨(2*c)⁻¹,by positivity⟩
  have hσ : 0 < σ := by change 0 < (2*c)⁻¹; positivity
  let M := (2*Real.pi*(σ:ℝ))⁻¹ ^ Fintype.card I
  have hM : 0 < M := by unfold M; positivity
  let ν := Measure.pi (fun _ : I ↦ circularGaussian σ)
  have hν : ν = (volume : Measure (I → ℂ)).withDensity (fun v ↦
      ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-c*directionLengthSq v))) := by
    have hFin (_ : I) : IsFiniteMeasure ((volume : Measure ℂ).withDensity (circularGaussianDensity σ)) := by
      rw [← circularGaussian_eq_withDensity hσ.ne']
      infer_instance
    unfold ν
    simp_rw [circularGaussian_eq_withDensity hσ.ne']
    rw [pi_eq_withDensity_prod (fun _ : I ↦ circularGaussianDensity σ)
      (fun _ ↦ measurable_circularGaussianDensity _) hFin]
    congr 1
    funext v
    have hRad (z : ℂ) : circularGaussianDensity σ z =
        ENNReal.ofReal ((2*Real.pi*(σ:ℝ))⁻¹) * ENNReal.ofReal (Real.exp (-c*‖z‖^2)) := by
      rw [circularGaussianDensity_eq_radial hσ,ENNReal.ofReal_mul (by positivity)]
      have hs : -‖z‖^2 / (2*(σ:ℝ)) = -c*‖z‖^2 := by
        change -‖z‖^2 / (2*(2*c)⁻¹) = _
        field_simp [hc.ne']
      rw [hs]
    simp_rw [hRad]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),← Real.exp_sum,← Finset.mul_sum]
    rfl
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun _ : I ↦ circularGaussian σ)))
  have hv : ν univ = 1 := measure_univ
  rw [hν,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hv
  intro h
  rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hM).ne'] at hv
  exact ENNReal.top_ne_one hv

private theorem power_mul_exp_neg_le (c : ℝ) (hc : 0 < c) (p : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^p * Real.exp (-c*x) ≤
      ((p.factorial : ℝ)*(2/c)^p*Real.exp (c/2)) * Real.exp (-(c/2)*x) := by
  let d := c/2
  have hd : 0 < d := half_pos hc
  have h := (div_le_iff₀ (by positivity : 0 < (p.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (x := d*(1+x)) (by positivity) p)
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.mpr hd.le) p)
  rw [mul_pow,← mul_assoc,← mul_pow,inv_mul_cancel₀ hd.ne',one_pow,one_mul] at h'
  calc
    _ ≤ (d⁻¹^p * (Real.exp (d*(1+x)) * p.factorial)) * Real.exp (-c*x) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
    _ = (p.factorial : ℝ) * d⁻¹^p * (Real.exp (d*(1+x)) * Real.exp (-c*x)) := by ring
    _ = _ := by
      rw [show d⁻¹ = 2/c from by dsimp [d]; field_simp [hc.ne']]
      have hExp : Real.exp (d*(1+x)) * Real.exp (-c*x) =
          Real.exp (c/2) * Real.exp (-(c/2)*x) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        dsimp [d]
        ring
      rw [hExp]
      ring

variable {W L k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "P" => FlagLowerEntry k → ℂ

theorem directionLengthSq_strictUpper_le_trace (z : Fin k → ℂ) (v : P) :
    directionLengthSq v ≤ ((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re := by
  let A := schurFlagUpperOfSpectral z v
  let e : FlagLowerEntry k ↪ (Fin k × Fin k) :=
    ⟨fun p ↦ (p.1,p.2.val),fun a b h ↦ Sigma.ext (congrArg Prod.fst h) (by
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      have hij : i = j := congrArg Prod.fst h
      subst j
      exact heq_of_eq (Subtype.ext (congrArg Prod.snd h)))⟩
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  change (∑ p, ‖v p‖^2) ≤ ∑ i, ∑ j, ‖A i j‖^2
  rw [← Fintype.sum_prod_type (f := fun p : Fin k × Fin k ↦ ‖A p.1 p.2‖^2)]
  let f (p : Fin k × Fin k) := ‖A p.1 p.2‖^2
  have hf (p : FlagLowerEntry k) : ‖v p‖^2 = f (e p) := by
    change ‖v p‖^2 = ‖schurFlagUpperOfSpectral z v p.1 p.2.val‖^2
    rw [schurFlagUpperOfSpectral_strict]
  simp_rw [hf]
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

def schurFlagHaarCovarianceReciprocal (d : R ≃ Site W L) (u : ComplexUnitary R) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i : Fin L, (schurFlagRingBlockCovariance d (schurFlagUnitaryColumns u) i).det.re ^ W)⁻¹)

def schurFlagDividedDominationConstant (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d)) : ℝ≥0∞ :=
  schurFlagComplementGaussianMoment (schurFlagReindexedRingSupport d) q ((6 * (W : ℝ≥0))⁻¹) *
    ENNReal.ofReal (((k*m).factorial : ℝ)*(2/(W:ℝ))^(k*m)*Real.exp ((W:ℝ)/2))

theorem schurFlagDividedDominationConstant_ne_top (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d)) :
    schurFlagDividedDominationConstant d q ≠ ⊤ :=
  ENNReal.mul_ne_top (schurFlagComplementGaussianMoment_ne_top _ _ _) ENNReal.ofReal_ne_top

theorem schurFlagFiniteFlagWeight_le_domination (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (u : ComplexUnitary R) (z : Fin k → ℂ) (v : P)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(W : ℝ≥0))⁻¹
    let Q := schurFlagUnitaryColumns u
    let A := schurFlagUpperOfSpectral z v
    ENNReal.ofReal (Real.exp (-(W:ℝ)*schurFlagRingSchurCost d Q A) /
      ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re^W) *
      schurFlagHaarDetMoment S q σ u z v ≤
      schurFlagDividedDominationConstant d q * schurFlagHaarCovarianceReciprocal d u *
        ENNReal.ofReal (Real.exp (-((W:ℝ)/2)*directionLengthSq v)) := by
  intro S σ Q A
  let α := schurFlagRingSchurCost d Q A
  let D := ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re^W
  let M := schurFlagComplementGaussianMoment S q σ
  have hα := (directionLengthSq_strictUpper_le_trace z v).trans
    (trace_conjTranspose_mul_le_schurFlagRingSchurCost d q hW Q A (schurFlagUnitaryColumns_gram u) hV)
  have hV₀ : 0 ≤ directionLengthSq v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hα₀ : 0 ≤ α := hV₀.trans hα
  have hPoly := power_mul_exp_neg_le (W:ℝ) (by exact_mod_cast hW) (k*m) α hα₀
  have hExp : Real.exp (-((W:ℝ)/2)*α) ≤ Real.exp (-((W:ℝ)/2)*directionLengthSq v) := by
    apply Real.exp_le_exp.mpr
    have hw : 0 ≤ (W:ℝ)/2 := by positivity
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hα hw)
  let P₀ := ((k*m).factorial : ℝ)*(2/(W:ℝ))^(k*m)*Real.exp ((W:ℝ)/2)
  have hP₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have h := hPoly.trans (mul_le_mul_of_nonneg_left hExp hP₀)
  have hMoment := schurFlagHaarDetMoment_le_poly_cost d q hW σ u z v hV
  change ENNReal.ofReal (Real.exp (-(W:ℝ)*α) / D) *
      schurFlagHaarDetMoment S q σ u z v ≤ _
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (-(W:ℝ)*α)) * ENNReal.ofReal D⁻¹) *
        (M * ENNReal.ofReal ((1+α)^(k*m))) := by gcongr
    _ = (M * ENNReal.ofReal D⁻¹) * ENNReal.ofReal ((1+α)^(k*m)*Real.exp (-(W:ℝ)*α)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1+α)^(k*m))]
      ac_rfl
    _ ≤ _ := by
      change _ ≤ (M * ENNReal.ofReal P₀) * ENNReal.ofReal D⁻¹ *
        ENNReal.ofReal (Real.exp (-((W:ℝ)/2)*directionLengthSq v))
      rw [show (M * ENNReal.ofReal P₀) * ENNReal.ofReal D⁻¹ *
          ENNReal.ofReal (Real.exp (-((W:ℝ)/2)*directionLengthSq v)) =
        (M * ENNReal.ofReal D⁻¹) *
          (ENNReal.ofReal P₀ * ENNReal.ofReal (Real.exp (-((W:ℝ)/2)*directionLengthSq v))) by ac_rfl,
        ← ENNReal.ofReal_mul hP₀]
      gcongr

theorem schurFlagFiniteDividedDensity_ne_top_of_HaarMoment (d : R ≃ Site W L)
    (q : SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W)
    (hHaar : (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂complexUnitaryHaar R) ≠ ⊤)
    (z : Fin k → ℂ) : schurFlagFiniteDividedDensity d q z ≠ ⊤ := by
  let C := schurFlagDividedDominationConstant d q
  let b (v : P) := ENNReal.ofReal (Real.exp (-((W:ℝ)/2)*directionLengthSq v))
  let γ := complexUnitaryHaar R
  have hb : (∫⁻ v, b v) ≠ ⊤ := by
    simpa only [b,neg_div] using lintegral_gaussian_energy_ne_top (FlagLowerEntry k) ((W:ℝ)/2)
      (by positivity)
  have hC : C ≠ ⊤ := schurFlagDividedDominationConstant_ne_top d q
  have hI (v : P) :
      (∫⁻ u, (let Q := schurFlagUnitaryColumns u
       let A := schurFlagUpperOfSpectral z v
       ENNReal.ofReal (Real.exp (-(W : ℝ) * schurFlagRingSchurCost d Q A) /
          ∏ i : Fin L, (schurFlagRingBlockCovariance d Q i).det.re ^ W) *
         schurFlagHaarDetMoment (schurFlagReindexedRingSupport d) q ((6*(W:ℝ≥0))⁻¹) u z v) ∂γ)
      ≤ (C * (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂γ)) * b v := by
    calc
      _ ≤ ∫⁻ u, (C * b v) * schurFlagHaarCovarianceReciprocal d u ∂γ := by
        apply lintegral_mono_ae
        filter_upwards [ae_haarFlag_rowPivots_ne_zero
          (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q)] with u hu
        rw [show (C * b v) * schurFlagHaarCovarianceReciprocal d u =
          C * schurFlagHaarCovarianceReciprocal d u * b v by ac_rfl]
        exact schurFlagFiniteFlagWeight_le_domination d q hW u z v hu
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)]
        let H := ∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂γ
        change (C*b v)*H = (C*H)*b v
        ac_rfl
  unfold schurFlagFiniteDividedDensity
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top
    (b := (C * (∫⁻ u, schurFlagHaarCovarianceReciprocal d u ∂γ)) * ∫⁻ v, b v)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hHaar) hb) ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hHaar)]
  exact lintegral_mono hI

end NHBandPoisson
