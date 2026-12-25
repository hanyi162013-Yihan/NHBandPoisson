module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryWindowCovariance
public import NHBandPoisson.OpenPathTwoFifthsBoundaryPairLimit

/-! Fixed windows from opposite ends converge jointly to independent
Gaussian windows with the half-line covariance. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openPathBoundaryWindow {m d : ℕ} (x : Fin (m + 1) → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin d) :=
  WithLp.toLp 2 (fun i ↦ x (openPathBoundaryWindowIndex m i))

theorem continuous_openPathBoundaryWindow (m d : ℕ) :
    Continuous (openPathBoundaryWindow (m := m) (d := d)) := by
  unfold openPathBoundaryWindow
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply _)

def openPathTwoFifthsBoundaryWindowMean (d : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  WithLp.toLp 2 (fun i ↦
    if i.1 = 0 then a * openPathTwoFifthsHalfLineGreen (i.2 : ℕ) 0
      else -a * openPathTwoFifthsHalfLineGreen (i.2 : ℕ) 0)

theorem posSemidef_openPathTwoFifthsBoundaryWindowCovariance (d : ℕ) :
    (openPathTwoFifthsBoundaryWindowCovariance d).PosSemidef := by
  let A₀ := openPathTwoFifthsBoundaryWindowCovariance d
  let A (n : ℕ) := ((openPathFlatPrecision (2 / 5) n)⁻¹).submatrix
    (openPathBoundaryWindowIndex (d := d) n) (openPathBoundaryWindowIndex (d := d) n)
  have hA (n : ℕ) : (A n).PosSemidef :=
    ((posDef_openPathFlatPrecision (by norm_num) (by norm_num) n).inv.posSemidef).submatrix _
  have hCov (i j : Fin 2 × Fin d) : Tendsto (fun n ↦ A n i j) atTop (𝓝 (A₀ i j)) :=
    tendsto_openPathTwoFifthsBoundaryWindowCovariance_of_length id tendsto_id i j
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · funext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, openPathTwoFifthsBoundaryWindowCovariance]
    by_cases h : i.1 = j.1
    · rw [ite_eq_left h.symm, ite_eq_left h, openPathTwoFifthsHalfLineGreen_symm (j.2 : ℕ) (i.2 : ℕ)]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · have hQ : Tendsto (fun n ↦ x ⬝ᵥ (A n *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (A₀ *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun i _ ↦ (tendsto_finsetSum _ fun j _ ↦ (hCov i j).mul_const (x j)).const_mul (x i)
    simpa only [star_trivial] using ge_of_tendsto' hQ (fun n ↦ by
      simpa only [star_trivial] using (hA n).dotProduct_mulVec_nonneg x)

theorem openPathFlatLinearTiltedIncrementLaw_map_boundaryWindow {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n d : ℕ} (v : Fin (n + 1) → ℝ) :
    (openPathFlatLinearTiltedIncrementLaw hq hq' v).map (openPathBoundaryWindow (d := d)) =
      multivariateGaussianProbabilityLaw
        (gaussianCoordinateMap (openPathBoundaryWindowIndex n) (openPathFlatLinearTiltShift q v))
        (((openPathFlatPrecision q n)⁻¹).submatrix (openPathBoundaryWindowIndex n) (openPathBoundaryWindowIndex n)) := by
  let A := (openPathFlatPrecision q n)⁻¹
  let u := openPathFlatLinearTiltShift q v
  let e := openPathBoundaryWindowIndex (d := d) n
  let f (x : EuclideanSpace ℝ (Fin (n + 1))) := (x + u).ofLp
  have hA := (posDef_openPathFlatPrecision hq hq' n).inv.posSemidef
  have hf : Measurable f := by unfold f; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, openPathFlatLinearTiltedIncrementLaw_eq_map_add hq hq' v,
    Measure.map_map (continuous_openPathBoundaryWindow n d).measurable hf]
  unfold openPathFlatQuadraticIncrementLaw
  rw [inv_one, one_smul]
  change (multivariateGaussian 0 A).map (openPathBoundaryWindow ∘ f) =
    multivariateGaussian (gaussianCoordinateMap e u) (A.submatrix e e)
  have he : openPathBoundaryWindow ∘ f = (gaussianCoordinateMap e) ∘ (fun x ↦ x + u) := rfl
  rw [he, ← Measure.map_map (gaussianCoordinateMap e).continuous.measurable (by fun_prop),
    multivariateGaussian_zero_map_add_right, multivariateGaussian_map_gaussianCoordinateMap u hA e]

theorem tendsto_openPathFlatLinearTiltedIncrementLaw_boundaryWindow
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (d : ℕ) {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ (openPathFlatLinearTiltedIncrementLaw (q := 2 / 5) (by norm_num) (by norm_num)
        (a n • openPathBoundaryDifference (m n))).map (openPathBoundaryWindow (d := d))) atTop
      (𝓝 (multivariateGaussianProbabilityLaw (openPathTwoFifthsBoundaryWindowMean d a₀)
        (openPathTwoFifthsBoundaryWindowCovariance d))) := by
  let r : ℝ := 2 / 5
  let A (n : ℕ) := (((openPathFlatPrecision r (m n))⁻¹).submatrix
    (openPathBoundaryWindowIndex (d := d) (m n)) (openPathBoundaryWindowIndex (d := d) (m n)))
  let v (n : ℕ) := a n • openPathBoundaryDifference (m n)
  let u (n : ℕ) := gaussianCoordinateMap (openPathBoundaryWindowIndex (d := d) (m n))
    (openPathFlatLinearTiltShift r (v n))
  let A₀ := openPathTwoFifthsBoundaryWindowCovariance d
  let u₀ := openPathTwoFifthsBoundaryWindowMean d a₀
  have hA (n : ℕ) : (A n).PosSemidef :=
    ((posDef_openPathFlatPrecision (by norm_num [r]) (by norm_num [r]) (m n)).inv.posSemidef).submatrix _
  have hCov (i j : Fin 2 × Fin d) : Tendsto (fun n ↦ A n i j) atTop (𝓝 (A₀ i j)) :=
    tendsto_openPathTwoFifthsBoundaryWindowCovariance_of_length m hm i j
  have hu (n : ℕ) (i : Fin 2 × Fin d) :
      let K := (openPathFlatPrecision r (m n))⁻¹
      let j := openPathBoundaryWindowIndex (m n) i
      u n i = a n * (K j 0 - K j (Fin.last (m n))) := by
    intro K j
    rw [show u n i = gaussianCoordinateMap (openPathBoundaryWindowIndex (m n))
      (openPathFlatLinearTiltShift r (v n)) i from rfl, gaussianCoordinateMap_apply]
    unfold openPathFlatLinearTiltShift v openPathBoundaryDifference
    change (K *ᵥ (a n • (Pi.single 0 1 - Pi.single (Fin.last (m n)) 1))) j = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.col_apply]
  have huT : Tendsto u atTop (𝓝 u₀) := by
    have h : Tendsto (fun n : ℕ ↦ fun i ↦ u n i) atTop (𝓝 fun i ↦ u₀ i) := tendsto_pi_nhds.mpr fun ⟨s, i⟩ ↦ by
      have h0 (n : ℕ) : openPathBoundaryWindowLeftIndex (m n) 0 = 0 := by
        apply Fin.ext
        simp [openPathBoundaryWindowLeftIndex]
      let j (n : ℕ) := openPathBoundaryWindowLeftIndex (m n) (i : ℕ)
      let K (n : ℕ) := (openPathFlatPrecision r (m n))⁻¹
      have hLeft : Tendsto (fun n ↦ K n (j n) 0) atTop (𝓝 (openPathTwoFifthsHalfLineGreen (i : ℕ) 0)) :=
        (tendsto_openPathFlatPrecision_inv_twoFifths_left_window m hm (i : ℕ) 0).congr fun n ↦ by rw [h0]
      have hCrossL : Tendsto (fun n ↦ K n (j n) (Fin.last (m n))) atTop (𝓝 0) := by
        refine (tendsto_openPathFlatPrecision_inv_twoFifths_cross_window m hm 0 (i : ℕ)).congr fun n ↦ ?_
        rw [h0, Fin.rev_zero]
        exact openPathFlatPrecision_inv_twoFifths_symm (m n) _ _
      have hCrossR : Tendsto (fun n ↦ K n (j n).rev 0) atTop (𝓝 0) :=
        (tendsto_openPathFlatPrecision_inv_twoFifths_cross_window m hm (i : ℕ) 0).congr fun n ↦ by rw [h0]
      have hRight : Tendsto (fun n ↦ K n (j n).rev (Fin.last (m n))) atTop (𝓝 (openPathTwoFifthsHalfLineGreen (i : ℕ) 0)) := by
        refine hLeft.congr fun n ↦ ?_
        rw [← Fin.rev_zero]
        exact (openPathFlatPrecision_inv_twoFifths_rev_all (m n) (j n) 0).symm
      fin_cases s
      · have h := ha.mul (hLeft.sub hCrossL)
        rw [sub_zero] at h
        refine h.congr fun n ↦ ?_
        rw [hu]
        rfl
      · have h := ha.mul (hCrossR.sub hRight)
        rw [zero_sub, mul_neg, ← neg_mul] at h
        refine h.congr fun n ↦ ?_
        rw [hu]
        rfl
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin d ↦ ℝ)).continuousAt.tendsto.comp h
  have h := tendsto_multivariateGaussianProbabilityLaw_of_entries u u₀ huT A A₀ hA
    (posSemidef_openPathTwoFifthsBoundaryWindowCovariance d) hCov
  refine h.congr fun n ↦ ?_
  exact (openPathFlatLinearTiltedIncrementLaw_map_boundaryWindow (d := d) (q := r) (by norm_num [r]) (by norm_num [r])
    (v n)).symm

end NHBandPoisson
