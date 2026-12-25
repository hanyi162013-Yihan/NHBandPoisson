module

public import NHBandPoisson.CrossoverCholeskySequentialHaar
public import NHBandPoisson.CrossoverCholeskyTangentVolume
public import NHBandPoisson.CrossoverCholeskyEndpointBridge

/-! Push the sequential Haar density onto the positive cone and
normalize it by the Frobenius tangent Jacobian at the identity. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverConeEndpointChart (k : ℕ) : Y[k]→M[k+1] :=
  crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k

theorem continuous_crossoverConeEndpointChart (k : ℕ) : Continuous (crossoverConeEndpointChart k) :=
  (continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    (continuous_crossoverCholeskyStateFromEndpoints k)

def crossoverConeInvariantVolume (k : ℕ) : Measure M[k+1] :=
  ENNReal.ofReal ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1))) •
    (crossoverCholeskySequentialHaarMeasure k).map (crossoverConeEndpointChart k)

theorem crossoverConeEndpointChart_leftTranslate (k : ℕ) (p q : Y[k]) :
    let A := (crossoverCholeskyStateFromEndpoints k p).2
    crossoverConeEndpointChart k (crossoverCholeskyEndpointLeftTranslate k p q)=
      A*crossoverConeEndpointChart k q*Aᴴ := by
  intro A
  unfold crossoverConeEndpointChart
  simp only [Function.comp_apply,crossoverConeFromCholeskyStateFromEndpoints_eq_gram,
    crossoverCholeskyEndpointLeftTranslate_matrix,Matrix.conjTranspose_mul,Matrix.mul_assoc,A]

theorem map_crossoverConeInvariantVolume_congruence (k : ℕ) (p : Y[k]) :
    let A := (crossoverCholeskyStateFromEndpoints k p).2
    (crossoverConeInvariantVolume k).map (fun X ↦ A*X*Aᴴ)=crossoverConeInvariantVolume k := by
  intro A
  let F (X : M[k+1]) := A*X*Aᴴ
  let C := crossoverConeEndpointChart k
  let L := crossoverCholeskyEndpointLeftTranslate k p
  have hF : Measurable F := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hC : Measurable C := (continuous_crossoverConeEndpointChart k).measurable
  have hL : Measurable L := measurable_crossoverCholeskyEndpointLeftTranslate k p
  have hEq : F ∘ C=C ∘ L := funext fun q ↦ (crossoverConeEndpointChart_leftTranslate k p q).symm
  unfold crossoverConeInvariantVolume
  change (_ • (crossoverCholeskySequentialHaarMeasure k).map C).map F=_ • (crossoverCholeskySequentialHaarMeasure k).map C
  rw [Measure.map_smul _ hF.aemeasurable,Measure.map_map hF hC,hEq,← Measure.map_map hC hL,
    map_crossoverCholeskyEndpointLeftTranslate_haar]

private theorem crossoverConeInvariantVolume_density_pullback (k : ℕ) (g : M[k+1]→ℝ≥0∞) (hg : Measurable g) :
    (crossoverConeInvariantVolume k).withDensity g=
      ((crossoverCholeskyEndpointVolume k).withDensity (fun p ↦
        ENNReal.ofReal ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1)))*
          ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)*g (crossoverConeEndpointChart k p))).map
        (crossoverConeEndpointChart k) := by
  let C := crossoverConeEndpointChart k
  let μ := crossoverCholeskyEndpointVolume k
  let c := ENNReal.ofReal ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1)))
  let d (p : Y[k]) := ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)
  have hC : Measurable C := (continuous_crossoverConeEndpointChart k).measurable
  have hd : Measurable d := (continuous_crossoverCholeskyEndpointHaarMultiplier k).measurable.ennreal_ofReal
  have hD : Measurable (fun p ↦ c*d p*g (C p)) := (measurable_const.mul hd).mul (hg.comp hC)
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ x,f x ∂(c • (μ.withDensity d).map C).withDensity g)=
    ∫⁻ x,f x ∂(μ.withDensity (fun p ↦ c*d p*g (C p))).map C
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hf,lintegral_smul_measure,smul_eq_mul,
    lintegral_map (hg.mul hf) hC,lintegral_map hf hC]
  let gf : Y[k] → ℝ≥0∞ := (fun x ↦ g x*f x) ∘ C
  let fC : Y[k] → ℝ≥0∞ := f ∘ C
  change c*(∫⁻ p,gf p ∂μ.withDensity d)=
    ∫⁻ p,fC p ∂μ.withDensity (fun p ↦ c*d p*g (C p))
  have hgf : Measurable gf := (hg.mul hf).comp hC
  have hfC : Measurable fC := hf.comp hC
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hgf,
    lintegral_withDensity_eq_lintegral_mul _ hD hfC,← lintegral_const_mul]
  · congr 1
    funext p
    change c*(d p*(g (C p)*f (C p)))=(c*d p*g (C p))*f (C p)
    simp only [mul_assoc]
  · exact hd.mul hgf

theorem crossoverWeightedCholeskyState_mass_one_of_invariant_cone_terminal_density
    {T : ℝ} (hT : 0<T) (k : ℕ) (g : M[k+1]→ℝ≥0∞) (hg : Measurable g)
    (hgC : Continuous (g ∘ crossoverConeEndpointChart k))
    (hLaw : (crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
      (crossoverConeInvariantVolume k).withDensity g)
    (hId : (g 1).toReal=crossoverConeContinuousRadialHeatKernel T (0:Fin (k+1)→ℝ) 0 /
      crossoverConeRadialVolumeScale (k+1)) :
    crossoverWeightedCholeskyState hT k Set.univ=1 := by
  let g' (p : Y[k]) := ENNReal.ofReal ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1)))*
    ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)*g (crossoverConeEndpointChart k p)
  have hA : Continuous (fun p ↦ ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)) :=
    ENNReal.continuous_ofReal.comp (continuous_crossoverCholeskyEndpointHaarMultiplier k)
  have hB : Continuous (fun p ↦ ENNReal.ofReal ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1)))*
      ENNReal.ofReal (crossoverCholeskyEndpointHaarMultiplier k p)) :=
    ENNReal.continuous_const_mul ENNReal.ofReal_ne_top |>.comp hA
  have h'g : Continuous g' := by
    refine hB.ennreal_mul hgC (fun p ↦ Or.inl ?_) (fun _ ↦ Or.inr ?_)
    · exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
        (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply crossoverWeightedCholeskyState_mass_one_of_continuous_terminal_density hT k g' h'g
  · exact hLaw.trans (crossoverConeInvariantVolume_density_pullback k g hg)
  · unfold g' crossoverConeEndpointChart crossoverCholeskyEndpointHaarMultiplier
    simp only [Function.comp_apply,crossoverCholeskyStateFromEndpoints_zero,crossoverConeFromCholeskyTerminalState_zero,
      Pi.zero_apply,mul_zero,Finset.sum_const_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0≤(2:ℝ)^(k+1+ginibreTriangularDimension (k+1))),hId]
    have hPos : (0:ℝ)<2^(k+1+ginibreTriangularDimension (k+1)) := by positivity
    exact mul_div_cancel_left₀ _ hPos.ne'

/-- The density of the free terminal law in the Cholesky chart relative to the
normalized invariant cone volume. -/
def crossoverFreeConeChartDensity {T : ℝ} (hT : 0<T) (k : ℕ) (p : Y[k]) : ℝ :=
  (crossoverCholeskyEndpointDensityKernel hT (fun i ↦ ((k:ℝ)-2*i)/4) k p Set.univ).toReal /
    ((2:ℝ)^(k+1+ginibreTriangularDimension (k+1))*crossoverCholeskyEndpointHaarMultiplier k p)

theorem continuous_crossoverFreeConeChartDensity {T : ℝ} (hT : 0<T) (k : ℕ) :
    Continuous (crossoverFreeConeChartDensity hT k) := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  have hMass := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
    (continuous_crossoverCholeskyEndpointFiniteMeasure hT v k))
  exact hMass.div ((continuous_crossoverCholeskyEndpointHaarMultiplier k).const_mul _)
    (fun p ↦ mul_ne_zero (by positivity) (Real.exp_ne_zero _))

theorem crossoverFreeConeChartDensity_pos {T : ℝ} (hT : 0<T) (k : ℕ) (p : Y[k]) :
    0<crossoverFreeConeChartDensity hT k p := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let := isFiniteMeasure_crossoverCholeskyEndpointDensityKernel hT v k p
  unfold crossoverFreeConeChartDensity
  apply div_pos
  · exact ENNReal.toReal_pos (crossoverCholeskyEndpointDensityKernel_mass_pos hT v k p).ne'
      (measure_ne_top _ _)
  · exact mul_pos (by positivity) (Real.exp_pos _)

theorem exists_crossoverFreeConeTerminalDensity {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∃ g : M[k+1]→ℝ≥0∞, Measurable g ∧
      g ∘ crossoverConeEndpointChart k=ENNReal.ofReal ∘ crossoverFreeConeChartDensity hT k ∧
      (crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
        (crossoverConeInvariantVolume k).withDensity g := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let C := crossoverConeEndpointChart k
  let f := ENNReal.ofReal ∘ crossoverFreeConeChartDensity hT k
  have hEmb : MeasurableEmbedding C := measurableEmbedding_crossoverConeFromCholeskyEndpoints k
  have hf : Continuous f := ENNReal.continuous_ofReal.comp (continuous_crossoverFreeConeChartDensity hT k)
  obtain ⟨g,hg,hComp⟩ := hEmb.exists_measurable_extend hf.measurable (fun _ ↦ ⟨0⟩)
  refine ⟨g,hg,hComp,?_⟩
  rw [crossoverConeInvariantVolume_density_pullback k g hg, map_crossoverFreeWeylConePathLaw_terminal_density]
  congr 2
  funext p
  have hp := congrFun hComp p
  change g (C p)=ENNReal.ofReal (crossoverFreeConeChartDensity hT k p) at hp
  let c := (2:ℝ)^(k+1+ginibreTriangularDimension (k+1))
  let d := crossoverCholeskyEndpointHaarMultiplier k p
  let m := crossoverCholeskyEndpointDensityKernel hT v k p Set.univ
  let := isFiniteMeasure_crossoverCholeskyEndpointDensityKernel hT v k p
  have hc : 0<c := by dsimp [c]; positivity
  have hd : 0<d := Real.exp_pos _
  change m=ENNReal.ofReal c*ENNReal.ofReal d*g (C p)
  rw [hp,← ENNReal.ofReal_mul hc.le]
  change m=ENNReal.ofReal (c*d)*ENNReal.ofReal (m.toReal/(c*d))
  rw [← ENNReal.ofReal_mul (mul_nonneg hc.le hd.le),mul_comm (c*d),div_mul_cancel₀ _ (mul_pos hc hd).ne',
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem crossoverWeightedCholeskyState_mass_one_iff_free_cone_terminal_density_at_identity
    {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverWeightedCholeskyState hT k Set.univ=1 ↔
      crossoverFreeConeChartDensity hT k (crossoverCholeskyEndpointZero k)=
        crossoverConeContinuousRadialHeatKernel T (0:Fin (k+1)→ℝ) 0 /
          crossoverConeRadialVolumeScale (k+1) := by
  have hReturn : crossoverFreeConeChartDensity hT k (crossoverCholeskyEndpointZero k)=
      crossoverCholeskySequentialReturn hT k := by
    simp only [crossoverFreeConeChartDensity,crossoverCholeskyEndpointHaarMultiplier,
      crossoverCholeskyStateFromEndpoints_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      Real.exp_zero,mul_one]
    exact crossoverWeylCholeskyEndpointDensityKernel_zero_mass hT k
  rw [hReturn]
  exact (crossoverCholeskySequentialReturn_eq_heatReturn_iff_mass_one hT k).symm

theorem map_crossoverConeInvariantVolume_withDensity_congruence (k : ℕ) (p : Y[k])
    (g : M[k+1]→ℝ≥0∞) (hg : Measurable g) :
    let A := (crossoverCholeskyStateFromEndpoints k p).2
    ((crossoverConeInvariantVolume k).withDensity g).map (fun X ↦ A*X*Aᴴ)=
      (crossoverConeInvariantVolume k).withDensity (fun X ↦ g (A⁻¹*X*(A⁻¹)ᴴ)) := by
  intro A
  let μ := crossoverConeInvariantVolume k
  let F (X : M[k+1]) := A*X*Aᴴ
  let G (X : M[k+1]) := A⁻¹*X*(A⁻¹)ᴴ
  have hA : IsUnit A.det := by
    change IsUnit (crossoverCholeskyStateFromEndpoints k p).2.det
    rw [det_crossoverCholeskyStateFromEndpoints]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  have hF : Measurable F := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hG : Measurable G := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hLeft (X : M[k+1]) : G (F X)=X := by
    unfold F G
    calc
      _=(A⁻¹*A)*X*(A⁻¹*A)ᴴ := by rw [Matrix.conjTranspose_mul]; noncomm_ring
      _=X := by rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  have hInv : μ.map F=μ := map_crossoverConeInvariantVolume_congruence k p
  change (μ.withDensity g).map F=μ.withDensity (g ∘ G)
  apply Measure.ext_of_lintegral
  intro f hf
  have hIntegrand : Measurable (fun x ↦ ((g ∘ G) x)*f x) := (hg.comp hG).mul hf
  calc
    _=∫⁻ x,g x*f (F x) ∂μ := by
      rw [lintegral_map hf hF]
      exact lintegral_withDensity_eq_lintegral_mul _ hg (hf.comp hF)
    _=∫⁻ x,((g ∘ G) x)*f x ∂μ.map F := by
      rw [lintegral_map hIntegrand hF]
      exact lintegral_congr (fun x ↦ by simp only [Function.comp_apply,hLeft])
    _=∫⁻ x,f x ∂μ.withDensity (g ∘ G) := by
      rw [hInv,lintegral_withDensity_eq_lintegral_mul _ (hg.comp hG) hf]
      rfl

theorem exists_crossoverFreeConeCongruenceTransitionDensity {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∃ g : M[k+1]→ℝ≥0∞, Measurable g ∧
      g ∘ crossoverConeEndpointChart k=ENNReal.ofReal ∘ crossoverFreeConeChartDensity hT k ∧
      ∀ p : Y[k],
        let A := (crossoverCholeskyStateFromEndpoints k p).2
        ((crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)).map
            (fun X ↦ A*X*Aᴴ)=
          (crossoverConeInvariantVolume k).withDensity (fun X ↦ g (A⁻¹*X*(A⁻¹)ᴴ)) := by
  obtain ⟨g,hg,hComp,hLaw⟩ := exists_crossoverFreeConeTerminalDensity hT k
  refine ⟨g,hg,hComp,?_⟩
  intro p A
  rw [hLaw]
  exact map_crossoverConeInvariantVolume_withDensity_congruence k p g hg

end NHBandPoisson
