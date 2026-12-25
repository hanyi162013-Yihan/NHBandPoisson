module

public import NHBandPoisson.CrossoverCompactHeatChartNormalization
public import NHBandPoisson.CrossoverGaussianWeightedRows

/-! The compact Haar log-density quadratic evaluated on a finite
linear filter has a Gaussian mean given by the filter's squared weights. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "V[" k "]" => (Fin k×Fin k→ℝ)

theorem continuous_crossoverCompactStandardHaarQuadratic (k : ℕ) :
    Continuous (crossoverCompactStandardHaarQuadratic k) := by
  let D := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V[k])
  have h : Continuous (fun x : V[k] ↦ fun _ : Fin 2 ↦ crossoverCompactHeatCoordinates 1 x) :=
    continuous_pi fun _ ↦ continuous_crossoverCompactHeatCoordinates 1
  exact continuous_const.mul (D.cont.comp h)

theorem crossoverCompactStandardHaarQuadratic_smul (k : ℕ) (a : ℝ) (x : V[k]) :
    crossoverCompactStandardHaarQuadratic k (a • x)=a^2*crossoverCompactStandardHaarQuadratic k x := by
  have h : crossoverCompactHeatCoordinates 1 (a • x)=a • crossoverCompactHeatCoordinates 1 x := by
    funext i
    simp only [crossoverCompactHeatCoordinates,Pi.smul_apply,smul_eq_mul]
    ring
  unfold crossoverCompactStandardHaarQuadratic
  rw [h,crossoverCompactHaarLogQuadratic_smul]

theorem exists_norm_crossoverCompactStandardHaarQuadratic_le (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ x : V[k],‖crossoverCompactStandardHaarQuadratic k x‖≤C*‖x‖^2 := by
  let D := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V[k])
  let n : ℝ := Fintype.card (Fin k×Fin k)
  refine ⟨(‖D‖/2)*n,by positivity,?_⟩
  intro x
  have hE : 0≤∑ p,x p^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSq := pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverCompactHeatCoordinates_le (1:ℝ) x) 2
  rw [Real.sqrt_one,one_mul,Real.sq_sqrt hE] at hSq
  have hSum : (∑ p,x p^2)≤n*‖x‖^2 := by
    calc
      _ ≤ ∑ _p : Fin k×Fin k,‖x‖^2 := by
        apply Finset.sum_le_sum
        intro p _
        rw [← sq_abs (x p),← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x p) 2
      _ = _ := by simp [n,nsmul_eq_mul]
  rw [Real.norm_eq_abs]
  exact ((abs_crossoverCompactHaarLogQuadratic_le (crossoverCompactHeatCoordinates 1 x)).trans
    (mul_le_mul_of_nonneg_left (hSq.trans hSum) (by positivity))).trans_eq (by ring)

theorem exists_abs_crossoverCompactStandardHaarQuadratic_sub_le (k : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ x y : V[k],
      |crossoverCompactStandardHaarQuadratic k x-crossoverCompactStandardHaarQuadratic k y|≤
        D*max ‖x‖ ‖y‖*‖x-y‖ := by
  let H := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V[k])
  let U := crossoverCompactHeatCoordinates (k:=k) 1
  have hU (x : V[k]) : ‖U x‖≤‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro p
    have hw₀ := (crossoverCompactFrobeniusWeight_pos p).le
    have hw₁ : crossoverCompactFrobeniusWeight p≤1 := by
      unfold crossoverCompactFrobeniusWeight
      split_ifs
      · exact le_rfl
      · apply inv_le_one_of_one_le₀
        simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by norm_num : (1:ℝ)≤2))
    simp only [U,crossoverCompactHeatCoordinates,Real.sqrt_one,one_mul,norm_mul,Real.norm_of_nonneg hw₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans (norm_le_pi_norm x p)
  have hSub (x y : V[k]) : U x-U y=U (x-y) := by
    ext p
    simp only [U,crossoverCompactHeatCoordinates,Pi.sub_apply,Real.sqrt_one,one_mul,mul_sub]
  refine ⟨‖H‖,norm_nonneg _,fun x y ↦ ?_⟩
  change |crossoverCompactHaarLogQuadratic (U x)-crossoverCompactHaarLogQuadratic (U y)|≤_
  calc
    _ ≤ ‖H‖*max ‖U x‖ ‖U y‖*‖U (x-y)‖ := by
      rw [← hSub]
      exact abs_crossoverCompactHaarLogQuadratic_sub_le _ _
    _ ≤ _ := by gcongr <;> exact hU _

def crossoverCompactHaarWeightedScore (k : ℕ) {J : Type*} [Fintype J] (a : J→ℝ) (x : J→V[k]) : ℝ :=
  crossoverCompactStandardHaarQuadratic k (∑ j,a j • x j)

theorem continuous_crossoverCompactHaarWeightedScore (k : ℕ) {J : Type*} [Fintype J] (a : J→ℝ) :
    Continuous (crossoverCompactHaarWeightedScore k a) := by
  apply (continuous_crossoverCompactStandardHaarQuadratic k).comp
  apply continuous_finsetSum
  intro j _
  exact (continuous_apply (A := fun _ : J ↦ V[k]) j).const_smul (a j)

theorem exists_norm_crossoverCompactHaarWeightedScore_le (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {J : Type} [Fintype J] (a : J→ℝ) (x : J→V[k]),
      ‖crossoverCompactHaarWeightedScore k a x‖≤(C*∑ j,(a j)^2)*∑ j,‖x j‖^2 := by
  obtain ⟨C,hC,hBound⟩ := exists_norm_crossoverCompactStandardHaarQuadratic_le k
  refine ⟨C,hC,?_⟩
  intro J _ a x
  have hTri : ‖∑ j,a j • x j‖≤∑ j,|a j| * ‖x j‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using (norm_sum_le (Finset.univ : Finset J) (fun j ↦ a j • x j))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |a j|) (fun j ↦ ‖x j‖)
  simp only [sq_abs] at hCS
  exact ((hBound _).trans (mul_le_mul_of_nonneg_left (hSq.trans hCS) hC)).trans_eq (by ring)

theorem integral_crossoverCompactHaarWeightedScore_gaussian (k : ℕ) (hk : 0<k)
    {J : Type*} [Fintype J] (a : J→ℝ) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    (∫ x,crossoverCompactHaarWeightedScore k a x ∂Measure.pi (fun _ : J ↦ γ))=
      (∑ j,(a j)^2)*(-2*crossoverCompactHeatTimeCoefficient k) := by
  intro γ
  let P := Measure.pi (fun _ : J ↦ γ)
  let S (x : J→V[k]) := ∑ j,a j • x j
  let d := ∑ j,(a j)^2
  let c := Real.sqrt d
  let R (x : V[k]) := c • x
  let F := crossoverCompactStandardHaarQuadratic k
  have hSc : Continuous S := by
    apply continuous_finsetSum
    intro j _
    exact (continuous_apply (A := fun _ : J ↦ V[k]) j).const_smul (a j)
  have hS : Measurable S := hSc.measurable
  have hRc : Continuous R := by
    change Continuous (fun x : V[k] ↦ c • x)
    exact continuous_id.const_smul c
  have hR : Measurable R := hRc.measurable
  have hF : Measurable F := (continuous_crossoverCompactStandardHaarQuadratic k).measurable
  have hLaw : P.map S=γ.map R := map_gaussianPi_weightedRows a
  change (∫ x,F (S x) ∂P)=_
  rw [← integral_map hS.aemeasurable hF.aestronglyMeasurable,hLaw,
    integral_map hR.aemeasurable hF.aestronglyMeasurable]
  have h : ∀ x,F (R x)=d*F x := by
    intro x
    change crossoverCompactStandardHaarQuadratic k (c • x)=_
    rw [crossoverCompactStandardHaarQuadratic_smul,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [h]
  rw [integral_const_mul,(integrable_and_integral_crossoverCompactStandardHaarQuadratic_gaussian k hk).2]

end NHBandPoisson
