module

public import NHBandPoisson.CrossoverUnrestrictedFrameGaussianLaw
public import NHBandPoisson.CrossoverCyclicShearRegressionBound
public import NHBandPoisson.CrossoverFrameSiteNormMoments

/-! Every site of the unrestricted frame has uniform standardized
moments in the same norm used for the quartic coupling. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "X" => HermitianMatrixCoordinates k

theorem crossoverFrameSitePowerSum_le_tangentComponent (x : X) (s : ℝ) (p : ℕ) :
    crossoverFrameSitePowerSum s p x ≤ ∑ j : K[k], |s * ginibreHermitianTangentComponent x j| ^ p := by
  have hs : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h (a : ℝ) : |s * a| ^ p ≤ |s * (Real.sqrt 2 * a)| ^ p := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2)]
    gcongr
    exact le_mul_of_one_le_left (abs_nonneg _) hs
  unfold crossoverFrameSitePowerSum
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_two, ginibreHermitianTangentComponent, ginibreComplexVectorRealification,
    WithLp.ofLp_toLp, eq_self, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun _ _ ↦ h _)
    (Finset.sum_le_sum fun _ _ ↦ h _))

set_option maxHeartbeats 5200000 in
theorem exists_lintegral_crossoverUnrestrictedFrameSitePowerSum_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k p : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {q W : ℝ},
      0 ≤ q → q ≤ 1 - δ → 0 < W → ∀ i : Fin (n + 1),
      (∫⁻ x, ENNReal.ofReal (crossoverFrameSitePowerSum (Real.sqrt W) p (x.2 i))
        ∂crossoverHierarchicalFrameCoupling n q W k) ≤ C := by
  let B := (12 / δ ^ 2) ^ 2
  let C := ENNReal.ofReal ((Real.sqrt B) ^ p * crossoverStdGaussianAbsMoment p)
  refine ⟨(Fintype.card K[k] : ℝ≥0∞) * C,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top, ?_⟩
  intro n hn q W hq hBulk hW i
  let L := n + 1
  let ν := quadraticRingReferenceGaussian q W L
  let μ := Measure.pi (fun _ : K[k] ↦ ν)
  let S : Matrix (Fin L) (Fin L) ℝ := W⁻¹ • (flatScorePrecision q L)⁻¹
  let Q := crossoverHierarchicalFrameCoupling n q W k
  let R := crossoverFrameGaussianComponents (k := k) (L := L)
  let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
  have hS : S.PosSemidef := (posDef_flatScorePrecision hq hδ hδ' hBulk _).inv.posSemidef.smul
    (inv_nonneg.mpr hW.le)
  have hDiag : S i i ≤ B / W := by
    have hCov := sum_norm_ginibreCyclicComplexRowCovariance_one_le hq hδ hδ' hBulk hn i
    rw [ginibreCyclicComplexRowCovariance_eq_map_real n (W := 1) hq hδ hBulk] at hCov
    simp only [inv_one, one_smul] at hCov
    have hA : ((flatScorePrecision q L)⁻¹) i i ≤ B := by
      refine le_trans (le_abs_self _) ?_
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact (Finset.single_le_sum (f := fun j : Fin L ↦
        ‖(Complex.ofRealHom.mapMatrix (flatScorePrecision q L)⁻¹) i j‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans hCov
    change W⁻¹ * ((flatScorePrecision q L)⁻¹) i i ≤ B / W
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hW.le)
  let f (v : EuclideanSpace ℝ (Fin L)) := |Real.sqrt W * v i| ^ p
  have hf : Measurable f := by unfold f; fun_prop
  let g (z : K[k] → EuclideanSpace ℝ (Fin L)) := ∑ j, ENNReal.ofReal (f (z j))
  have hg : Measurable g := Finset.measurable_fun_sum _ fun j _ ↦
    hf.ennreal_ofReal.comp (measurable_pi_apply j)
  have hOne (j : K[k]) : (∫⁻ z : K[k] → EuclideanSpace ℝ (Fin L), ENNReal.ofReal (f (z j)) ∂μ) ≤ C := by
    rw [(measurePreserving_eval (μ := fun _ : K[k] ↦ ν) j).lintegral_comp hf.ennreal_ofReal]
    obtain ⟨hI, hB⟩ := integral_abs_pow_multivariateGaussian_coordinate_standardized_le hS i hW hDiag p
    change (∫⁻ v, ENNReal.ofReal (f v) ∂multivariateGaussian 0 S) ≤ C
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hB
  calc
    _ ≤ ∫⁻ x, g (R x.2) ∂Q := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (crossoverFrameSitePowerSum (Real.sqrt W) p (x.2 i)) ≤
        ∑ j, ENNReal.ofReal (f (R x.2 j))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (crossoverFrameSitePowerSum_le_tangentComponent _ _ _)
    _ = ∫⁻ z, g z ∂μ := by
      have hR : Measurable R := measurable_crossoverFrameGaussianComponents _ _
      have hQ := map_crossoverUnrestrictedFrameGaussianComponents_eq_pi hq hδ hBulk hW n k
      change (∫⁻ x, g ((R ∘ Prod.snd) x) ∂Q) = _
      rw [← lintegral_map hg (hR.comp measurable_snd), ← Measure.map_map hR measurable_snd, hQ]
    _ ≤ _ := by
      unfold g
      have hG (j : K[k]) : Measurable (fun z : K[k] → EuclideanSpace ℝ (Fin L) ↦
          ENNReal.ofReal (f (z j))) := hf.ennreal_ofReal.comp (measurable_pi_apply j)
      rw [lintegral_finsetSum _ (fun j _ ↦ hG j)]
      calc
        _ ≤ ∑ _ : K[k], C := Finset.sum_le_sum fun j _ ↦ hOne j
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end NHBandPoisson
