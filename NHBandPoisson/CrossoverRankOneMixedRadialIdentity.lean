module

public import NHBandPoisson.CrossoverRankOneMixedAngularBound
public import NHBandPoisson.CrossoverExponentialRadialScale

/-! The mixed angular density is exactly the absolute radial
integral taken after integrating the regular sites with signs. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "S" => (I ⊕ I)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRadialScalingEquiv (α : Type*) (W : ℝ) (hW : W ≠ 0) :
    (α → ℝ) ≃ᵐ (α → ℝ) where
  toFun z i := z i/W
  invFun z i := z i*W
  left_inv z := funext fun i ↦ div_mul_cancel₀ _ hW
  right_inv z := funext fun i ↦ mul_div_cancel_right₀ _ hW
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).div_const _
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).mul_const _

theorem integral_crossoverRankOneLocalBorder_regularRadials_rate_eq_mean
    (b y : J → ℝ) (a : ℂ) (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ)
    (A : Finset J) (R : J → ℂ) (n : ℕ) (W : ℝ) (q : ℂ) (T : J → ℂ) (hW : 0<W)
    (hA : ∀ i ∈ A, crossoverRankOneRadialMoment n 0 W q (T i) ≠ 0) :
    (∫ x : A → ℝ, (∏ i : A, (q+T i.val*(x i:ℂ))^n) *
        (crossoverRankOneLocalBorder b y
          (crossoverRankOneReplaceRadials A (fun i ↦ (x i:ℂ)) R) a P Q).det
          ∂Measure.pi (fun _ ↦ expMeasure W)) =
      (∏ i : A, crossoverRankOneRadialMoment n 0 W q (T i.val)) *
        (crossoverRankOneLocalBorder b y (crossoverRankOneReplaceRadials A
          (fun i ↦ crossoverRankOneRadialMoment n 1 W q (T i.val) /
            crossoverRankOneRadialMoment n 0 W q (T i.val)) R) a P Q).det := by
  let e := crossoverRadialScalingEquiv A W hW.ne'
  have hE : MeasurePreserving e (Measure.pi (fun _ : A ↦ expMeasure 1))
      (Measure.pi (fun _ : A ↦ expMeasure W)) := measurePreserving_crossoverUnitExpScale_pi hW
  rw [← hE.integral_comp']
  exact integral_crossoverRankOneLocalBorder_regularRadialsOn_eq_mean b y a P Q A R n W q T hA

theorem crossoverRankOneReplaceRadials_regular_eq_mixed
    (D : Finset J) (n : ℕ) (q : ℝ) (y : J → ℝ) (R : J → ℂ) :
    crossoverRankOneReplaceRadials (crossoverRegularScalarEdges D)
      (fun i ↦ crossoverRankOneRadialMeanField n q y i.val) R =
      crossoverRankOneMixedRadialField D n q y R := by
  funext i
  have h : i ∈ crossoverRegularScalarEdges D ↔ ¬((prev i ∈ D) ∨ i ∈ D) := by
    simp only [crossoverRegularScalarEdges,Finset.mem_filter,Finset.mem_univ,true_and,not_or]
  unfold crossoverRankOneReplaceRadials crossoverRankOneMixedRadialField
  by_cases hi : i ∈ crossoverRegularScalarEdges D
  · rw [dite_eq_left hi,ite_eq_right (h.mp hi)]
  · rw [dite_eq_right hi,ite_eq_left (Classical.not_not.mp (mt h.mpr hi))]

set_option maxHeartbeats 1000000 in
theorem crossoverRankOneMixedAngularDensity_eq_abs_regularIntegral
    (D : Finset J) (n : ℕ) (a : ℂ) (b y : J → ℝ) (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ)
    (hA : ∀ i ∈ crossoverRegularScalarEdges D, crossoverRankOneRadialMoment n 0 (n+1:ℝ)
      ((‖a‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor (y (prev i)) (y i)) ≠ 0) :
    let A := crossoverRegularScalarEdges D
    let E := crossoverRankOneRadialDefectSites D
    let q := ‖a‖^2
    let W := (n+1:ℝ)
    let T (i : J) := crossoverRankOneAngularFactor (y (prev i)) (y i)
    let v (R : E → ℝ) := crossoverRankOneReplaceRadials E (fun i ↦ (R i:ℂ)) 0
    crossoverRankOneMixedAngularDensity D n a b y P Q =
      ∫⁻ R : E → ℝ, ENNReal.ofReal ‖(∏ i : E, ((q:ℂ)+T i.val*(R i:ℂ))^n) *
        (∫ x : A → ℝ, (∏ i : A, ((q:ℂ)+T i.val*(x i:ℂ))^n) *
          (crossoverRankOneLocalBorder b y
            (crossoverRankOneReplaceRadials A (fun i ↦ (x i:ℂ)) (v R)) a P Q).det
            ∂Measure.pi (fun _ ↦ expMeasure W))‖ ∂Measure.pi (fun _ ↦ expMeasure W) := by
  intro A E q W T v
  have hW : 0<W := by unfold W; positivity
  let M (i : J) := crossoverRankOneRadialMoment n 0 W (q:ℂ) (T i)
  let B (R : E → ℝ) := (crossoverRankOneLocalBorder b y
    (crossoverRankOneMixedRadialField D n q y (v R)) a P Q).det
  let F (R : E → ℝ) := ∏ i : E, ((q:ℂ)+T i.val*(R i:ℂ))^n
  let P₀ := ∏ i ∈ A, M i
  have hInt (R : E → ℝ) :
      (∫ x : A → ℝ, (∏ i : A, ((q:ℂ)+T i.val*(x i:ℂ))^n) *
        (crossoverRankOneLocalBorder b y (crossoverRankOneReplaceRadials A
          (fun i ↦ (x i:ℂ)) (v R)) a P Q).det ∂Measure.pi (fun _ ↦ expMeasure W)) =
        P₀*B R := by
    rw [integral_crossoverRankOneLocalBorder_regularRadials_rate_eq_mean b y a P Q A (v R)
      n W (q:ℂ) T hW hA,Finset.prod_coe_sort (s := A) (f := M)]
    change P₀*(crossoverRankOneLocalBorder b y
      (crossoverRankOneReplaceRadials A (fun i ↦ crossoverRankOneRadialMeanField n q y i.val) (v R))
      a P Q).det = _
    rw [crossoverRankOneReplaceRadials_regular_eq_mixed]
  simp only [hInt]
  unfold crossoverRankOneMixedAngularDensity crossoverRankOneMixedDefectRadialIntegral
  change ENNReal.ofReal ‖P₀‖ * (∫⁻ R : E → ℝ,
    (∏ i : E, ENNReal.ofReal (‖(q:ℂ)+T i.val*(R i:ℂ)‖^n))*ENNReal.ofReal ‖B R‖
    ∂Measure.pi (fun _ ↦ expMeasure W)) =
      ∫⁻ R : E → ℝ, ENNReal.ofReal ‖F R*(P₀*B R)‖ ∂Measure.pi (fun _ ↦ expMeasure W)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro R
  simp only [F,norm_mul,norm_prod,norm_pow]
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ ↦ by positivity)),ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  exact mul_left_comm _ _ _

end NHBandPoisson
