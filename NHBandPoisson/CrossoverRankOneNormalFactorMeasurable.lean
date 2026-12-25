module

public import NHBandPoisson.CrossoverRankOneSpatialOverlapLimit
public import NHBandPoisson.CrossoverRankOneNormalMinorLimit

/-! Measurability of the full finite-width normal factor, including
the radial moments and the total matrix inverse. -/

@[expose] public noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

@[local fun_prop]
private theorem measurable_crossoverMatrixInverse {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] {f : X → Matrix I I ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)⁻¹) := by
  have h : Measurable (fun A : Matrix I I ℂ ↦ A⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact h.comp hf

@[local fun_prop]
private theorem measurable_crossoverMatrixConjTranspose {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] {f : X → Matrix I J ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᴴ) :=
  continuous_id.matrix_conjTranspose.measurable.comp hf

@[local fun_prop]
private theorem measurable_crossoverMatrixMul {I J K X : Type*} [Fintype J] [MeasurableSpace X]
    {f : X → Matrix I J ℂ} {g : X → Matrix J K ℂ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x*g x) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg)))

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem measurable_crossoverRankOneFiniteRegularMean (k : ℕ) (a : ℂ) :
    Measurable (crossoverRankOneFiniteRegularMean (n:=l) k a) := by
  apply measurable_pi_iff.mpr
  intro i
  let T (y : J → ℝ) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  have hT : Measurable T := by unfold T crossoverRankOneAngularFactor; fun_prop
  have h (p : ℕ) : Measurable (fun y ↦ crossoverRankOneRadialMoment k p (k+1) (Complex.normSq a:ℂ) (T y)) := by
    unfold crossoverRankOneRadialMoment
    have hh : Measurable (fun v : (J → ℝ)×ℝ ↦
      ((Complex.normSq a:ℂ)+T v.1*(v.2/(k+1):ℝ))^k*(v.2/(k+1):ℝ)^p) := by fun_prop
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  exact (h 1).div (h 0)

set_option maxHeartbeats 1800000 in
theorem measurable_crossoverRankOneRegularSiteEdge (hL : 3≤l+1) (a : ℂ) {Ω : Type*} [MeasurableSpace Ω]
    {b y : Ω → J → ℝ} {R : Ω → J → ℂ} (hb : Measurable b) (hy : Measurable y) (hR : Measurable R) :
    Measurable (fun x ↦ crossoverRankOneRegularSiteEdge (b x) (y x) (R x) a) := by
  let T (x : Ω) := crossoverRankOneRegularMean a (y x)
  have hT (i : J) : Measurable (fun x ↦ T x i) := by
    unfold T crossoverRankOneRegularMean crossoverRankOneAngularFactor
    fun_prop
  let F (x : Ω) (i : J) :=
    crossoverRankOneRegularCoefficients (a,crossoverRankOneLocalIncrement (b x) (y x) i)
  have hF (i : J) (c : Fin 9) : Measurable (fun x ↦ F x i c) := by
    fin_cases c <;>
      simp [F,crossoverRankOneRegularCoefficients,crossoverRankOneRealLocalCoefficients,
        crossoverRankOneLocalIncrement,crossoverRankOneAngularFactor] <;> fun_prop
  have hBase (i j : J ⊕ J) : Measurable (fun x ↦ crossoverRankOneRegularCoefficientMatrix l (F x) i j) := by
    simp only [crossoverRankOneRegularCoefficientMatrix,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply]
    apply Finset.measurable_fun_sum
    intro c _
    apply Finset.measurable_fun_sum
    intro k _
    simp only [Matrix.single_apply]
    split_ifs
    · exact hF k c
    · exact measurable_const
  have hEq (x : Ω) :
      crossoverRankOneRegularSiteEdge (b x) (y x) (R x) a =
        crossoverRankOneRegularCoefficientMatrix l (F x)+
          Matrix.diagonal (Sum.elim (fun i ↦ R x i-T x i) (fun _ ↦ 0)) := by
    rw [← crossoverRankOneRegularSiteEdge_eq_coefficients hL]
    rw [← crossoverRankOneRegularSiteEdge_sub_radials a (b x) (y x) (R x) (T x)]
    abel
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp only [hEq,Matrix.add_apply,Matrix.diagonal_apply]
  apply (hBase i j).add
  split_ifs
  · cases i with
    | inl i => exact ((measurable_pi_apply i).comp hR).sub (hT i)
    | inr i => exact measurable_const
  · exact measurable_const

set_option maxHeartbeats 1800000 in
theorem measurable_crossoverRankOnePhysicalNormalFactor (a : ℂ) {Ω : Type*} [MeasurableSpace Ω]
    {b y : Ω → J → ℝ} {D : Ω → Matrix (J ⊕ J) (J ⊕ J) ℂ}
    (hb : Measurable b) (hy : Measurable y) (hD : Measurable D) :
    Measurable (fun x ↦ crossoverRankOnePhysicalNormalFactor a (b x) (y x) (D x)) := by
  let F (x : Ω) := crossoverRankOnePhysicalMass (b x)
  let U (x : Ω) := crossoverRankOneAngularScalar (y x)
  let v (x : Ω) := crossoverRankOnePositiveNormal (F x)
  let z (x : Ω) := crossoverRankOneReciprocalNormal (F x)
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [F,crossoverRankOnePhysicalMass,cyclicPrefixValues_eq_sum_prefixBonds]
    fun_prop
  have hU : Measurable U := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [U,crossoverRankOneAngularScalar_eq_exp,cyclicPrefixValues_eq_sum_prefixBonds]
    fun_prop
  have hv : Measurable v := by
    apply measurable_pi_iff.mpr
    intro i
    unfold v crossoverRankOnePositiveNormal
    fun_prop
  have hz : Measurable z := by
    apply measurable_pi_iff.mpr
    intro i
    unfold z crossoverRankOneReciprocalNormal
    fun_prop
  let L (x : Ω) := crossoverPairedNormalColumns (fun i ↦ U x i*v x i) (fun i ↦ (z x i:ℂ))
  let R (x : Ω) := crossoverPairedNormalColumns (fun i ↦ (v x i:ℂ)) (fun i ↦ U x i*z x i)
  have hC (s t : Ω → J → ℂ) (hs : Measurable s) (ht : Measurable t) :
      Measurable (fun x ↦ crossoverPairedNormalColumns (s x) (t x)) := by
    apply measurable_pi_iff.mpr
    rintro (i|i)
    all_goals
      apply measurable_pi_iff.mpr
      rintro (j|j)
      all_goals
        simp only [crossoverPairedNormalColumns,Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply,Matrix.zero_apply]
        fun_prop
  have hL : Measurable L := hC _ _ (measurable_pi_iff.mpr fun i ↦ by fun_prop)
    (measurable_pi_iff.mpr fun i ↦ by fun_prop)
  have hR : Measurable R := hC _ _ (measurable_pi_iff.mpr fun i ↦ by fun_prop)
    (measurable_pi_iff.mpr fun i ↦ by fun_prop)
  let d := (((1-‖a‖^2:ℝ):ℂ)⁻¹*(3/2:ℂ))
  change Measurable (fun x ↦ (crossoverRankOnePhysicalReciprocalJacobian (b x):ℂ)*
    ((L x)ᴴ*(D x)⁻¹*R x).det/d)
  have hJ := (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb)
  have hDet := (by fun_prop : Continuous fun A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ ↦ A.det).measurable
  exact ((Complex.continuous_ofReal.measurable.comp hJ).mul (hDet.comp
    (measurable_crossoverMatrixMul
      (measurable_crossoverMatrixMul (measurable_crossoverMatrixConjTranspose hL)
        (measurable_crossoverMatrixInverse hD)) hR))).div_const d

end NHBandPoisson
