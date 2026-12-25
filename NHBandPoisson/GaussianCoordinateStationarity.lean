module

public import NHBandPoisson.GaussianLimitFromCoordinateProducts
public import Mathlib.Probability.ConditionalProbability

/-! A stationary law for coordinate refreshes with Gaussian
regression coefficients is Gaussian, independently of any mark
that every refresh leaves fixed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

def gaussianCoordinateErase (i : ι) (a : ι → ℝ) (x : E) : E :=
  x-x i • WithLp.toLp 2 a

theorem continuous_gaussianCoordinateErase (i : ι) (a : ι → ℝ) :
    Continuous (gaussianCoordinateErase i a) :=
  continuous_id.sub ((PiLp.continuous_apply 2 _ i).smul continuous_const)

def gaussianCoordinateRefresh (i : ι) (a : ι → ℝ) (p : ℝ × E) : E :=
  p.1 • WithLp.toLp 2 a+gaussianCoordinateErase i a p.2

theorem continuous_gaussianCoordinateRefresh (i : ι) (a : ι → ℝ) :
    Continuous (gaussianCoordinateRefresh i a) :=
  (continuous_fst.smul continuous_const).add ((continuous_gaussianCoordinateErase i a).comp continuous_snd)

def markedGaussianCoordinateRefresh {X : Type*} (i : ι) (a : ι → ℝ)
    (p : ℝ × (X × E)) : X × E :=
  (p.2.1,gaussianCoordinateRefresh i a (p.1,p.2.2))

theorem measurable_markedGaussianCoordinateRefresh {X : Type*} [MeasurableSpace X]
    (i : ι) (a : ι → ℝ) : Measurable (markedGaussianCoordinateRefresh (X := X) i a) :=
  (measurable_fst.comp measurable_snd).prodMk ((continuous_gaussianCoordinateRefresh i a).measurable.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

variable [DecidableEq ι]

set_option maxHeartbeats 6800000 in
theorem eq_multivariateGaussian_of_stationary_coordinateRefresh
    (P : ProbabilityMeasure E) (v : ℝ≥0) (hv : 0 < v)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hDiag : ∀ i, S i i = (v:ℝ))
    (a : ι → ι → ℝ) (hA : ∀ i j, a i j = S i j/(v:ℝ))
    (hOne : ∀ i, a i i = 1)
    (hInv : ∀ i, ((gaussianReal 0 v).prod (P : Measure E)).map
      (gaussianCoordinateRefresh i (a i)) = (P : Measure E)) :
    P = (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E) := by
  let R (i : ι) := P.map (gaussianCoordinateErase i (a i))
  have hZ (i : ι) : ∀ᵐ x ∂(R i : Measure E), x i = 0 := by
    change ∀ᵐ x ∂(P : Measure E).map (gaussianCoordinateErase i (a i)), x i = 0
    have hM := (continuous_gaussianCoordinateErase i (a i)).measurable
    rw [ae_map_iff hM.aemeasurable (measurableSet_eq_fun
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable measurable_const)]
    exact ae_of_all _ fun x ↦ by
      change x i-x i*a i i = 0
      rw [hOne,mul_one,sub_self]
  have hEq (i : ι) : (gaussianCoordinateResample v (a i) (R i) : Measure E) = (P : Measure E) := by
    let γ := gaussianReal 0 v
    let T := gaussianCoordinateErase i (a i)
    let F (p : ℝ × E) := p.1 • WithLp.toLp 2 (a i)+p.2
    have hT := (continuous_gaussianCoordinateErase i (a i)).measurable
    have hF : Measurable F := ((continuous_fst.smul continuous_const).add continuous_snd).measurable
    change (γ.prod ((P : Measure E).map T)).map F = _
    rw [← Measure.map_id (μ := γ),Measure.map_prod_map γ (P : Measure E) measurable_id hT,
      Measure.map_map hF (measurable_id.prodMap hT)]
    exact hInv i
  have hT := tendsto_multivariateGaussian_of_coordinateResamples (fun _ ↦ P) v hv S hS hDiag
    (fun i _ ↦ a i) (fun i _ ↦ R i) (fun i j ↦ hA i j ▸ tendsto_const_nhds)
    (fun i _ ↦ hOne i) (fun i _ ↦ hZ i) (fun i ↦ by
      simp only [hEq i,tvDist_self]
      exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds hT

set_option maxHeartbeats 9000000 in
theorem eq_prod_multivariateGaussian_of_stationary_markedCoordinateRefresh
    {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure (X × E))
    (v : ℝ≥0) (hv : 0 < v)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hDiag : ∀ i, S i i = (v:ℝ))
    (a : ι → ι → ℝ) (hA : ∀ i j, a i j = S i j/(v:ℝ))
    (hOne : ∀ i, a i i = 1)
    (hInv : ∀ i, ((gaussianReal 0 v).prod (P : Measure (X × E))).map
      (markedGaussianCoordinateRefresh i (a i)) = (P : Measure (X × E))) :
    P = (P.map Prod.fst).prod (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure E) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (P : Measure (X × E))
  let γ := gaussianReal 0 v
  let G := multivariateGaussian 0 S
  change μ = (μ.map Prod.fst).prod G
  apply Measure.ext_prod
  intro A B hA₀ hB
  let V : Set (X × E) := Prod.fst ⁻¹' A
  have hV : MeasurableSet V := measurable_fst hA₀
  have hVB : V ∩ Prod.snd ⁻¹' B = A ×ˢ B := rfl
  rw [Measure.prod_prod,Measure.map_apply measurable_fst hA₀]
  by_cases hMass : μ V = 0
  · rw [hMass,zero_mul]
    exact measure_mono_null (fun p hp ↦ hp.1) hMass
  let μV := cond μ V
  have hμV : IsProbabilityMeasure μV := cond_isProbabilityMeasure hMass
  let Pᵥ : ProbabilityMeasure E :=
    ⟨μV.map Prod.snd,(Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hμV⟩
  have hInvV (i : ι) : (γ.prod (Pᵥ : Measure E)).map (gaussianCoordinateRefresh i (a i)) = Pᵥ := by
    let F := markedGaussianCoordinateRefresh (X := X) i (a i)
    let T := gaussianCoordinateRefresh i (a i)
    let D : ℝ × (X × E) → ℝ × E := Prod.map id Prod.snd
    have hF : Measurable F := measurable_markedGaussianCoordinateRefresh _ _
    have hT : Measurable T := (continuous_gaussianCoordinateRefresh _ _).measurable
    have hD : Measurable D := measurable_id.prodMap measurable_snd
    have hFV : F ⁻¹' V = (Set.univ : Set ℝ) ×ˢ V := by ext p; simp [F,markedGaussianCoordinateRefresh,V]
    have hRestr : (γ.prod (μ.restrict V)).map F = μ.restrict V := by
      have h := congrArg (fun N : Measure (X × E) ↦ N.restrict V) (hInv i)
      rw [Measure.restrict_map hF hV,hFV,← Measure.prod_restrict,Measure.restrict_univ] at h
      exact h
    have hCond : (γ.prod μV).map F = μV := by
      change (γ.prod ((μ V)⁻¹ • μ.restrict V)).map F = (μ V)⁻¹ • μ.restrict V
      rw [Measure.prod_smul_right,Measure.map_smul _ hF.aemeasurable,hRestr]
    have hProd : (γ.prod μV).map D = γ.prod (μV.map Prod.snd) := by
      rw [← Measure.map_prod_map γ μV measurable_id measurable_snd,Measure.map_id]
    change (γ.prod (μV.map Prod.snd)).map T = μV.map Prod.snd
    rw [← hProd,Measure.map_map hT hD,← show Prod.snd ∘ F = T ∘ D from rfl,
      ← Measure.map_map measurable_snd hF,hCond]
  have hEq := eq_multivariateGaussian_of_stationary_coordinateRefresh
    Pᵥ v hv S hS hDiag a hA hOne hInvV
  have hApply := congrArg (fun P₀ : ProbabilityMeasure E ↦ (P₀ : Measure E) B) hEq
  change μV.map Prod.snd B = G B at hApply
  rw [Measure.map_apply measurable_snd hB,show μV = cond μ V from rfl,
    cond_apply hV,hVB] at hApply
  rw [← hApply,← mul_assoc,ENNReal.mul_inv_cancel hMass (measure_ne_top μ _),one_mul]

end NHBandPoisson
