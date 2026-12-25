module

public import NHBandPoisson.ComplexWishartDensity
public import NHBandPoisson.HermitianConeMeasure

/-! The Wishart law relative to the congruence-invariant cone measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators ComplexOrder

namespace NHBandPoisson

instance hermitianConeMeasure_sigmaFinite (k : ℕ) : SigmaFinite (hermitianConeMeasure k) := by
  unfold hermitianConeMeasure
  apply MeasureTheory.SigmaFinite.withDensity_of_ne_top'
  intro x
  unfold hermitianConeWeight
  dsimp only
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem complexWishartSquareDensityConstant_ne_zero (k : ℕ) :
    complexWishartSquareDensityConstant k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    have hPi : 0 < (Real.pi⁻¹)^k := pow_pos (inv_pos.mpr Real.pi_pos) _
    exact mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.ofReal_pos.mpr hPi).ne') ih

theorem complexWishartDensityConstant_ne_zero (k p : ℕ) :
    complexWishartDensityConstant k p ≠ 0 :=
  ENNReal.div_ne_zero.mpr ⟨complexWishartSquareDensityConstant_ne_zero k,
    complexWishartDeterminantTiltMass_ne_top k p⟩

theorem complexWishartDensityConstant_ne_top (k p : ℕ) :
    complexWishartDensityConstant k p ≠ ⊤ :=
  ENNReal.div_ne_top (complexWishartSquareDensityConstant_ne_top k)
    (complexWishartDeterminantTiltMass_ne_zero k p)

def complexWishartConeWeight {k : ℕ} (n : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (A.det.re^n * Real.exp (-A.trace.re))

theorem measurable_complexWishartConeWeight (k n : ℕ) :
    Measurable (complexWishartConeWeight (k := k) n) :=
  ((((Complex.continuous_re.comp continuous_id.matrix_det).pow n).mul
    (Real.continuous_exp.comp ((Complex.continuous_re.comp continuous_id.matrix_trace).neg))).measurable).ennreal_ofReal

theorem complexWishartCoordinateDensity_eq_coneWeight {k : ℕ} (p : ℕ)
    (x : HermitianMatrixCoordinates k) :
    complexWishartCoordinateDensity p x =
      complexWishartDensityConstant k p *
        (hermitianConeWeight x * complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)) := by
  classical
  let A := hermitianMatrixOfCoordinates x
  by_cases hA : A.PosDef
  · have hD : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
    unfold complexWishartCoordinateDensity complexWishartSquareWeight hermitianConeWeight complexWishartConeWeight
    dsimp only
    rw [ite_eq_left hA,ite_eq_left hA,← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    let a := A.det.re
    let e := Real.exp (-A.trace.re)
    change e*a^p = (a^k)⁻¹*(a^(k+p)*e)
    rw [pow_add,← mul_assoc (a^k)⁻¹,← mul_assoc (a^k)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hD.ne'),one_mul,mul_comm]
  · unfold complexWishartCoordinateDensity complexWishartSquareWeight hermitianConeWeight
    dsimp only
    rw [ite_eq_right hA,ite_eq_right hA,zero_mul,zero_mul]

/-- The Wishart readout is absolutely continuous with respect to the invariant cone measure. -/
theorem complexWishartLaw_map_hermitianReadout_eq_coneDensity (k p : ℕ) :
    (complexWishartLaw (k+p) k).map hermitianMatrixReadout =
      (hermitianConeMeasure k).withDensity (fun x ↦ complexWishartDensityConstant k p *
        complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)) := by
  rw [complexWishartLaw_map_hermitianReadout_eq_withDensity,hermitianConeMeasure]
  let g (x : HermitianMatrixCoordinates k) := complexWishartDensityConstant k p *
    complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)
  have hg : Measurable g := measurable_const.mul ((measurable_complexWishartConeWeight k (k+p)).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable)
  change volume.withDensity (complexWishartCoordinateDensity p) =
    (volume.withDensity hermitianConeWeight).withDensity g
  rw [← withDensity_mul _ (measurable_hermitianConeWeight k) hg]
  congr 1
  funext x
  rw [complexWishartCoordinateDensity_eq_coneWeight]
  exact mul_left_comm _ _ _

theorem lintegral_complexWishartConeWeight_ne_top {k n : ℕ} (hkn : k ≤ n) :
    (∫⁻ x, complexWishartConeWeight n (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) ≠ ⊤ := by
  let p := n-k
  have hn : k+p = n := Nat.add_sub_of_le hkn
  let f (x : HermitianMatrixCoordinates k) := complexWishartConeWeight n (hermitianMatrixOfCoordinates x)
  have hf : Measurable f := (measurable_complexWishartConeWeight k n).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable
  have hC := complexWishartDensityConstant_ne_zero k p
  have hB := complexWishartLaw_map_hermitianReadout_eq_coneDensity k p
  change (complexWishartLaw (k+p) k).map hermitianMatrixReadout =
    (hermitianConeMeasure k).withDensity (fun x ↦ complexWishartDensityConstant k p *
      complexWishartConeWeight (k+p) (hermitianMatrixOfCoordinates x)) at hB
  have h := congrArg (fun μ : Measure (HermitianMatrixCoordinates k) ↦ μ Set.univ) hB
  rw [Measure.map_apply (continuous_hermitianMatrixReadout k).measurable MeasurableSet.univ,
    Set.preimage_univ,measure_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_const_mul' _ _ (complexWishartDensityConstant_ne_top k p),hn] at h
  change (∫⁻ x, f x ∂hermitianConeMeasure k) ≠ ⊤
  intro hTop
  change 1 = complexWishartDensityConstant k p * (∫⁻ x, f x ∂hermitianConeMeasure k) at h
  rw [hTop,ENNReal.mul_top hC] at h
  exact ENNReal.one_ne_top h

theorem ae_hermitianConeMeasure_posDef (k : ℕ) :
    ∀ᵐ x ∂hermitianConeMeasure k, (hermitianMatrixOfCoordinates x).PosDef := by
  unfold hermitianConeMeasure
  rw [ae_withDensity_iff (measurable_hermitianConeWeight k)]
  filter_upwards with x hx
  by_contra h
  apply hx
  unfold hermitianConeWeight
  exact ite_eq_right h

theorem ae_hermitianConeMeasure_pi_posDef (L k : ℕ) :
    ∀ᵐ xs ∂Measure.pi (fun _ : Fin L ↦ hermitianConeMeasure k),
      ∀ i, (hermitianMatrixOfCoordinates (xs i)).PosDef := by
  apply Filter.eventually_all.mpr
  intro i
  exact (quasiMeasurePreserving_eval (fun _ : Fin L ↦ hermitianConeMeasure k) i).ae
    (ae_hermitianConeMeasure_posDef k)

end NHBandPoisson
