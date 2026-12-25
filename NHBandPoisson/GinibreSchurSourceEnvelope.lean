module

public import NHBandPoisson.SchurFlagTraceLogBound
public import NHBandPoisson.SchurFlagCostLowerBound
public import NHBandPoisson.CircularGaussianAffineLaplace
public import NHBandPoisson.DiagonalDensity
public import NHBandPoisson.SchurFlagDeterminantBounds

/-! The upper-triangular Schur source can be integrated after reserving one unit of the Schur cost. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {W L k m : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "R" => F ⊕ Fin m
local notation "T" => FlagLowerEntry k

private theorem lintegral_complex_standard_exp_sq :
    (∫⁻ x : ℂ, ENNReal.ofReal (Real.exp (-‖x‖^2))) = ENNReal.ofReal Real.pi := by
  let f (x : ℂ) := ENNReal.ofReal (Real.exp (-‖x‖^2))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hρ (x : ℂ) : circularGaussianDensity (1/2) x = (ENNReal.ofReal Real.pi)⁻¹*f x := by
    have hfin : circularGaussianDensity (1/2) x ≠ ∞ := by
      rw [circularGaussianDensity_eq_ofReal (by norm_num : (0:ℝ≥0) < 1/2)]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hfin,circularGaussian_half_density_toReal,
      ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),ENNReal.ofReal_inv_of_pos Real.pi_pos]
  have hMass : (∫⁻ x : ℂ, circularGaussianDensity (1/2) x) = 1 := by
    have h : (circularGaussian (1/2)) Set.univ = 1 := measure_univ
    rwa [circularGaussian_eq_withDensity (by norm_num),withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
  simp_rw [hρ] at hMass
  rw [lintegral_const_mul _ hf] at hMass
  have hπ₀ : ENNReal.ofReal Real.pi ≠ 0 := (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  have h := congrArg (fun y : ℝ≥0∞ ↦ ENNReal.ofReal Real.pi*y) hMass
  rw [← mul_assoc,ENNReal.mul_inv_cancel hπ₀ ENNReal.ofReal_ne_top,one_mul,mul_one] at h
  exact h

theorem lintegral_schurUpper_gaussian (k : ℕ) :
    (∫⁻ v : FlagLowerEntry k → ℂ, ENNReal.ofReal (Real.exp (-(∑ i, ‖v i‖^2)))) =
      (ENNReal.ofReal Real.pi)^(Fintype.card (FlagLowerEntry k)) := by
  let f (x : ℂ) := ENNReal.ofReal (Real.exp (-‖x‖^2))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (by fun_prop)
  have h (v : FlagLowerEntry k → ℂ) : ENNReal.ofReal (Real.exp (-(∑ i, ‖v i‖^2))) =
      ∏ i, f (v i) := by
    unfold f
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
      ← Real.exp_sum,← Finset.sum_neg_distrib]
  simp_rw [h]
  rw [lintegral_pi_prod (fun _ ↦ f) (fun _ ↦ hf)]
  simp only [f,lintegral_complex_standard_exp_sq,Finset.prod_const,Finset.card_univ]

theorem sum_norm_sq_schurUpper_le_gramTrace (z : F → ℂ) (v : T → ℂ) :
    (∑ i, ‖v i‖^2) ≤
      ((schurFlagUpperOfSpectral z v)ᴴ*schurFlagUpperOfSpectral z v).trace.re := by
  let A := schurFlagUpperOfSpectral z v
  let e (p : T) : F × F := (p.1,p.2.val)
  have he : Function.Injective e := by
    intro p q h
    obtain ⟨i,j,hij⟩ := p
    obtain ⟨a,b,hab⟩ := q
    have hi := congrArg Prod.fst h
    have hj := congrArg Prod.snd h
    change i=a at hi
    change j=b at hj
    subst a b
    rfl
  rw [trace_re_conjTranspose_mul_eq_sum_directionLengthSq]
  unfold directionLengthSq
  change (∑ i, ‖v i‖^2) ≤ ∑ i : F, ∑ j : F, ‖A i j‖^2
  rw [← Fintype.sum_prod_type (f:=fun p : F × F ↦ ‖A p.1 p.2‖^2)]
  apply Finset.sum_le_sum_of_injOn e he.injOn (Finset.image_subset_iff.mpr fun _ _ ↦ Finset.mem_univ _)
  · intro p _
    rw [show A (e p).1 (e p).2 = v p from schurFlagUpperOfSpectral_strict z v p]
  · exact fun p _ _ ↦ sq_nonneg _

private theorem det_schurFlagUpperOfSpectral_eq_diagonal_prod (z : F → ℂ) (v : T → ℂ) :
    (schurFlagUpperOfSpectral z v).det = ∏ i, z i := by
  rw [Matrix.det_of_isUpperTriangular (schurFlagUpperOfSpectral_isUpperTriangular z v)]
  simp only [schurFlagUpperOfSpectral_diag]

set_option maxHeartbeats 2700000 in
/-- Integrating the strict upper entries leaves the frame-action envelope of Lemma 11.15. -/
theorem lintegral_schurFlagRing_source_cost_le_frame
    (d : R ≃ Site W L) (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (hW : 0 < W) (V : Matrix R F ℂ) (z : F → ℂ)
    (hOrth : Vᴴ*V=1) (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) p) V r).det ≠ 0)
    (hT : ∀ i, (schurFlagRingBlockMass d V i).PosDef)
    (hC : ∀ i, (schurFlagRingBlockCovariance d V i).PosDef)
    {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) (hDet : Complex.normSq (∏ i, z i)=q^k) :
    let G := schurFlagRingFrameAction d V
    (∫⁻ v : T → ℂ, ENNReal.ofReal (Real.exp (-(u+1)*
      schurFlagRingSchurCost d V (schurFlagUpperOfSpectral z v)-(W:ℝ)*G))) ≤
      ENNReal.ofReal (Real.exp (-u*((k:ℝ)*(L:ℝ)*q)-((W:ℝ)-u*q)*G)) *
        (ENNReal.ofReal Real.pi)^(Fintype.card T) := by
  intro G
  let α (v : T → ℂ) := schurFlagRingSchurCost d V (schurFlagUpperOfSpectral z v)
  let g (v : T → ℂ) := ENNReal.ofReal (Real.exp (-(∑ i, ‖v i‖^2)))
  let c := ENNReal.ofReal (Real.exp (-u*((k:ℝ)*(L:ℝ)*q)-((W:ℝ)-u*q)*G))
  have hSmall (v : T → ℂ) : (∑ i, ‖v i‖^2) ≤ α v :=
    (sum_norm_sq_schurUpper_le_gramTrace z v).trans
      (trace_conjTranspose_mul_le_schurFlagRingSchurCost d p hW V _ hOrth hV)
  have hFrame (v : T → ℂ) : (k:ℝ)*(L:ℝ)*q-q*G ≤ α v := by
    rcases hq.eq_or_lt with he | hp
    · subst q
      simpa only [mul_zero,zero_mul,sub_zero] using
        (Finset.sum_nonneg (fun i _ ↦ sq_nonneg ‖v i‖)).trans (hSmall v)
    · apply schurFlagRingSchurCost_lower_bound_frameAction d V _ q hp _ hT hC
      rwa [det_schurFlagUpperOfSpectral_eq_diagonal_prod]
  calc
    _ ≤ ∫⁻ v, c*g v := by
      apply lintegral_mono
      intro v
      change ENNReal.ofReal (Real.exp (-(u+1)*α v-(W:ℝ)*G)) ≤ c*g v
      unfold c g
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h := mul_le_mul_of_nonneg_left (hFrame v) hu
      nlinarith only [h,hSmall v]
    _ = _ := by
      rw [lintegral_const_mul' c g ENNReal.ofReal_ne_top,show (∫⁻ v, g v) =
        (ENNReal.ofReal Real.pi)^(Fintype.card T) from lintegral_schurUpper_gaussian k]

end NHBandPoisson
