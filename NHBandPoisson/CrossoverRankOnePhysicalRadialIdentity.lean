module

public import NHBandPoisson.CrossoverRankOneMixedRadialIdentity
public import NHBandPoisson.CrossoverRankOnePhysicalChartBorder

/-! The exact regular radial integrations in the bordered formula
also integrate the signed physical site determinant. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => (Fin 1 × Fin 1)
local notation "A" => ((X × Fin l) ⊕ X)
local notation "I" => (J × X)
local notation "S" => (I ⊕ I)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneSiteMatrix (b y : J → ℝ) (a : ℂ)
    (Q₀ : Matrix A (X × Fin l) ℂ) (R : J → ℂ) :
    Matrix ((X × Fin l) ⊕ (X × Fin l)) ((X × Fin l) ⊕ (X × Fin l)) ℂ :=
  let e := ginibreCycleModeToRingIndex l X
  let g := fun i ↦ crossoverRankOneScalarMatrix (Real.exp (-b (prev i)/2):ℂ)
  let h := fun i ↦ crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let Y := crossoverRankOneAngularFrame y
  let B := (ginibreRingFlavorDiagonal (fun i ↦ crossoverRankOneScalarMatrix (R i)*(Y i).val)).submatrix e e
  let Θ := (ginibreRingThetaMatrix g h).submatrix e e
  let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
  let U := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
  let D := U*ginibreFlavoredCycleDifference l*U⁻¹
  ginibreSpecialSiteCompressed B Θ K D a Q₀

def crossoverRankOneSiteDeterminant (b y : J → ℝ) (a : ℂ)
    (Q₀ : Matrix A (X × Fin l) ℂ) (R : J → ℂ) : ℂ :=
  (crossoverRankOneSiteMatrix b y a Q₀ R).det

def crossoverRankOnePhysicalMixedRadialAbsolute (D : Finset J) (n : ℕ) (a : ℂ)
    (b y : J → ℝ) (Q₀ : Matrix A (X × Fin l) ℂ) : ℝ≥0∞ :=
  let A₀ := crossoverRegularScalarEdges D
  let E := crossoverRankOneRadialDefectSites D
  let q := ‖a‖^2
  let W := (n+1:ℝ)
  let T (i : J) := crossoverRankOneAngularFactor (y (prev i)) (y i)
  let v (R : E → ℝ) := crossoverRankOneReplaceRadials E (fun i ↦ (R i:ℂ)) 0
  ∫⁻ R : E → ℝ, ENNReal.ofReal ‖(∏ i : E, ((q:ℂ)+T i.val*(R i:ℂ))^n) *
    (∫ x : A₀ → ℝ, (∏ i : A₀, ((q:ℂ)+T i.val*(x i:ℂ))^n) *
      crossoverRankOneSiteDeterminant b y a Q₀
        (crossoverRankOneReplaceRadials A₀ (fun i ↦ (x i:ℂ)) (v R))
      ∂Measure.pi (fun _ ↦ expMeasure W))‖ ∂Measure.pi (fun _ ↦ expMeasure W)

theorem exists_crossoverRankOnePhysicalMixedRadialAbsolute_eq
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) :
    ∃ Q₀ : Matrix A (X × Fin l) ℂ, ∃ P : Matrix S (Fin 2) ℂ, ∃ Q : Matrix (Fin 2) S ℂ,
      Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l) ∈ Matrix.unitaryGroup A ℂ ∧ Pᴴ*P=1 ∧ Q*Qᴴ=1 ∧
      ∀ (D : Finset J) (n : ℕ) (a : ℂ),
      (∀ i ∈ crossoverRegularScalarEdges D, crossoverRankOneRadialMoment n 0 (n+1:ℝ)
        ((‖a‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor (y (prev i)) (y i)) ≠ 0) →
      crossoverRankOnePhysicalMixedRadialAbsolute D n a b y Q₀ =
        ENNReal.ofReal (((l+1:ℕ):ℝ)^2*crossoverRankOnePhysicalJacobian b) *
          crossoverRankOneMixedAngularDensity D n a b y P Q := by
  obtain ⟨Q₀,P,Q,hQ₀,hP,hQ,H⟩ := exists_crossoverRankOnePhysicalChartBorder b y m hy
  refine ⟨Q₀,P,Q,hQ₀,hP,hQ,?_⟩
  intro D n a hA
  let c := ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalJacobian b:ℂ) *
    crossoverNormalBorderSign ((X × Fin l) ⊕ (X × Fin l)) (X ⊕ X)
  have hC : ‖c‖ = ((l+1:ℕ):ℝ)^2*crossoverRankOnePhysicalJacobian b := by
    simp only [c,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
      Real.norm_of_nonneg (crossoverRankOnePhysicalJacobian_nonneg b),norm_crossoverNormalBorderSign,mul_one]
  have hDet (R : J → ℂ) :
      crossoverRankOneSiteDeterminant b y a Q₀ R =
        c*(crossoverRankOneLocalBorder b y R a P Q).det := H R a
  unfold crossoverRankOnePhysicalMixedRadialAbsolute
  rw [crossoverRankOneMixedAngularDensity_eq_abs_regularIntegral D n a b y P Q hA]
  simp only [hDet]
  rw [← hC,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro R
  simp only [mul_left_comm _ c,integral_const_mul,norm_mul]
  simp only [← ENNReal.ofReal_mul (norm_nonneg _),← norm_mul]

end NHBandPoisson
