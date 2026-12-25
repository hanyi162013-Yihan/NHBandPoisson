module

public import NHBandPoisson.CrossoverConeHeatOrbitalLaw
public import NHBandPoisson.CrossoverConeRadialHeatTangent
public import NHBandPoisson.CriticalRingEigenlineCoordinateLimit
public import NHBandPoisson.MeasureTotalVariationBoundedIntegral
public import Mathlib.Analysis.Calculus.DSlope

/-! The analytic orbital probability has a standard Hermitian Gaussian
tangent at the identity, in Frobenius coordinates. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "Y[" k "]" => Fin k→ℝ
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

private theorem continuous_crossoverConeExpDividedSlope : Continuous (dslope Real.exp 0) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x=0
  · subst x
    exact continuousAt_dslope_same.mpr (Real.differentiable_exp _)
  · exact (continuousAt_dslope_of_ne h).mpr Real.continuous_exp.continuousAt

private def crossoverConeHeatTangentReadout (k : ℕ) (T : ℝ) (P : M[k]) : E[k] :=
  WithLp.toLp 2 (ginibreHermitianFrobeniusReadout ((((Real.sqrt T)⁻¹:ℝ):ℂ) • (P-1)))

private theorem continuous_crossoverConeHeatTangentReadout (k : ℕ) (T : ℝ) :
    Continuous (crossoverConeHeatTangentReadout k T) := by
  let B (P : M[k]) := (((Real.sqrt T)⁻¹:ℝ):ℂ) • (P-1)
  have hC₀ : Continuous (fun P : M[k] ↦ P-1) := continuous_id.sub continuous_const
  have hC : Continuous B := hC₀.const_smul (((Real.sqrt T)⁻¹:ℝ):ℂ)
  exact (PiLp.continuous_toLp 2 _).comp
    ((continuous_ginibreHermitianFrobeniusReadout (k:=k)).comp (f:=B) hC)

private def crossoverConeOrbitalSecant (k : ℕ) (T : ℝ) (p : Y[k]×U[k]) : E[k] :=
  ginibreHermitianOrbitalReadout
    (fun i ↦ p.1 i*dslope Real.exp 0 (Real.sqrt T*p.1 i),p.2)

private theorem continuous_crossoverConeOrbitalSecant (k : ℕ) :
    Continuous (fun p : ℝ×(Y[k]×U[k]) ↦ crossoverConeOrbitalSecant k p.1 p.2) := by
  let L (p : ℝ×(Y[k]×U[k])) : Y[k]×U[k] :=
    (fun i ↦ p.2.1 i*dslope Real.exp 0 (Real.sqrt p.1*p.2.1 i),p.2.2)
  have hL : Continuous L := by
    apply Continuous.prodMk _ continuous_snd.snd
    apply continuous_pi
    intro i
    have hX : Continuous (fun p : ℝ×(Y[k]×U[k]) ↦ p.2.1 i) :=
      (continuous_apply i).comp continuous_snd.fst
    exact hX.mul (continuous_crossoverConeExpDividedSlope.comp
      ((Real.continuous_sqrt.comp continuous_fst).mul hX))
  exact (continuous_ginibreHermitianOrbitalReadout (k:=k)).comp (f:=L) hL

private theorem crossoverConeOrbitalSecant_zero (k : ℕ) (p : Y[k]×U[k]) :
    crossoverConeOrbitalSecant k 0 p=ginibreHermitianOrbitalReadout p := by
  unfold crossoverConeOrbitalSecant
  congr 1
  apply Prod.ext
  · funext i
    simp only [Real.sqrt_zero,zero_mul,dslope_same,Real.deriv_exp,Real.exp_zero,mul_one]
  · rfl

/-- The analytic cone law centered at the identity and scaled by the
inverse square root of time, read in Hermitian Frobenius coordinates. -/
def crossoverConeIdentityHeatFrobeniusTangentLaw (k : ℕ) {T : ℝ} (hT : 0<T) :
    ProbabilityMeasure E[k] :=
  (crossoverConeIdentityHeatOrbitalLaw k hT).map
    (fun P ↦ WithLp.toLp 2 (ginibreHermitianFrobeniusReadout
      ((((Real.sqrt T)⁻¹:ℝ):ℂ) • (P-1))))

private theorem crossoverConeHeatTangentReadout_orbital (k : ℕ) {T : ℝ} (hT : 0<T)
    (p : Y[k]×U[k]) :
    crossoverConeHeatTangentReadout k T (crossoverConeOrbitalReadout k p)=
      crossoverConeOrbitalSecant k T ((fun i ↦ (Real.sqrt T)⁻¹*p.1 i),p.2) := by
  let s := Real.sqrt T
  have hs : s≠0 := (Real.sqrt_pos.mpr hT).ne'
  have hρ (x : ℝ) : s*(s⁻¹*x)=x := by rw [← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  let V := Unitary.conjStarAlgAut ℂ M[k] p.2
  let D : M[k] := Matrix.diagonal (fun i ↦ (Real.exp (p.1 i):ℂ))
  let B : M[k] := Matrix.diagonal (fun i ↦ ((s⁻¹*p.1 i*dslope Real.exp 0 (s*(s⁻¹*p.1 i)):ℝ):ℂ))
  change WithLp.toLp 2 (ginibreHermitianFrobeniusReadout ((((s⁻¹:ℝ):ℂ)) • (V D-1))) =
    WithLp.toLp 2 (ginibreHermitianFrobeniusReadout (V B))
  have hB : (((s⁻¹:ℝ):ℂ)) • (D-1)=B := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [D,B,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq,hρ]
      have h := sub_smul_dslope Real.exp 0 (p.1 i)
      simp only [sub_zero,Real.exp_zero,smul_eq_mul] at h
      rw [show (1:ℂ)=((1:ℝ):ℂ) from Complex.ofReal_one.symm,← Complex.ofReal_sub,← Complex.ofReal_mul]
      congr 1
      rw [← h,mul_assoc]
    · simp [D,B,Matrix.one_apply_ne hij,hij]
  rw [← map_one V,← map_sub,← map_smul V,hB]

private theorem crossoverConeIdentityHeatFrobeniusTangentLaw_eq_orbitalSecant (k : ℕ)
    {T : ℝ} (hT : 0<T) :
    (crossoverConeIdentityHeatFrobeniusTangentLaw k hT : Measure E[k]) =
      (((crossoverConeIdentityRadialHeatLaw (k:=k) hT : Measure Y[k]).map
        (fun y i ↦ (Real.sqrt T)⁻¹*y i)).prod (complexUnitaryHaar (Fin k))).map
          (crossoverConeOrbitalSecant k T) := by
  let R := crossoverConeOrbitalReadout k
  let S := crossoverConeHeatTangentReadout k T
  let G := crossoverConeOrbitalSecant k T
  let A (y : Y[k]) (i : Fin k) := (Real.sqrt T)⁻¹*y i
  let μ := (crossoverConeIdentityRadialHeatLaw (k:=k) hT : Measure Y[k])
  let ν := complexUnitaryHaar (Fin k)
  have hR : Measurable R := (continuous_crossoverConeOrbitalReadout k).measurable
  have hS : Measurable S := (continuous_crossoverConeHeatTangentReadout k T).measurable
  have hG : Measurable G := ((continuous_crossoverConeOrbitalSecant k).comp
    ((continuous_const : Continuous (fun _ : Y[k]×U[k] ↦ T)).prodMk continuous_id)).measurable
  have hA : Measurable A := measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  change ((μ.prod ν).map R).map S=((μ.map A).prod ν).map G
  rw [Measure.map_map hS hR,← Measure.map_id (μ:=ν),
    Measure.map_prod_map _ _ hA measurable_id,Measure.map_map hG (hA.prodMap measurable_id),Measure.map_id]
  congr 1
  exact funext (crossoverConeHeatTangentReadout_orbital k hT)

theorem tendsto_crossoverConeIdentityHeatFrobeniusTangentLaw (k : ℕ)
    {t : ℕ→ℝ} (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverConeIdentityHeatFrobeniusTangentLaw k (ht n)) atTop
      (𝓝 (⟨stdGaussian E[k],inferInstance⟩ : ProbabilityMeasure E[k])) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let A (n : ℕ) := ((crossoverConeIdentityRadialHeatLaw (k:=k) (ht n) : Measure Y[k]).map
    (fun y i ↦ (Real.sqrt (t n))⁻¹*y i))
  let ν := complexUnitaryHaar (Fin k)
  let μ := ginibreWeylGaussianLaw k
  let P (n : ℕ) := (A n).prod ν
  let Q := μ.prod ν
  let G (n : ℕ) (p : Y[k]×U[k]) := f (crossoverConeOrbitalSecant k (t n) p)
  let G₀ (p : Y[k]×U[k]) := f (ginibreHermitianOrbitalReadout p)
  let J (T : ℝ) (p : Y[k]×U[k]) : ℝ×(Y[k]×U[k]) := (T,p)
  have hJ (T : ℝ) : Continuous (J T) := continuous_const.prodMk continuous_id
  have hC (T : ℝ) : Continuous (crossoverConeOrbitalSecant k T) :=
    (continuous_crossoverConeOrbitalSecant k).comp (f:=J T) (hJ T)
  have hG (n : ℕ) : Continuous (G n) := f.continuous.comp (hC (t n))
  have hT (p : Y[k]×U[k]) : Tendsto (fun n ↦ G n p) atTop (𝓝 (G₀ p)) := by
    have h : Tendsto (fun n ↦ (t n,p)) atTop (𝓝 ((0:ℝ),p)) := ht₀.prodMk_nhds tendsto_const_nhds
    have h' := ((f.continuous.comp (continuous_crossoverConeOrbitalSecant k)).tendsto ((0:ℝ),p)).comp h
    change Tendsto (fun n ↦ G n p) atTop (𝓝 (f (crossoverConeOrbitalSecant k 0 p))) at h'
    rwa [show f (crossoverConeOrbitalSecant k 0 p)=G₀ p from
      congrArg f (crossoverConeOrbitalSecant_zero k p)] at h'
  have hB (n : ℕ) (p : Y[k]×U[k]) : ‖G n p‖≤‖f‖ := f.norm_coe_le_norm _
  have hQ : Tendsto (fun n ↦ ∫ p,G n p ∂Q) atTop (𝓝 (∫ p,G₀ p ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (hG n).aestronglyMeasurable) (integrable_const _) (fun n ↦ ae_of_all _ (hB n))
      (ae_of_all _ hT)
  have (n : ℕ) : IsProbabilityMeasure (A n) := inferInstance
  have hTV := (tendsto_tvDist_crossoverConeIdentityRadialHeatLaw_tangent k ht ht₀).const_mul ‖f‖
  simp only [mul_zero] at hTV
  have hErr : Tendsto (fun n ↦ (∫ p,G n p ∂P n)-(∫ p,G n p ∂Q)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hTV
    rw [Real.norm_eq_abs]
    have h := abs_integral_sub_le_mul_tvDist_of_bound (P n) Q (hG n).measurable
      (fun p ↦ by rw [← Real.norm_eq_abs]; exact hB n p)
    change _≤‖f‖*tvDist ((A n).prod ν) (μ.prod ν) at h
    rwa [tvDist_prod_right_eq_of_probability] at h
  have hP := hErr.add hQ
  simp only [zero_add,sub_add_cancel] at hP
  have hStd : (∫ p,G₀ p ∂Q) = ∫ x,f x ∂stdGaussian E[k] := by
    rw [← ginibreGaussianWeylOrbitalLaw_eq_stdGaussian,ginibreGaussianWeylOrbitalLaw]
    symm
    exact integral_map (continuous_ginibreHermitianOrbitalReadout.measurable.aemeasurable)
      f.continuous.aestronglyMeasurable
  rw [hStd] at hP
  refine hP.congr fun n ↦ ?_
  rw [crossoverConeIdentityHeatFrobeniusTangentLaw_eq_orbitalSecant]
  exact (integral_map ((hC (t n)).measurable.aemeasurable) f.continuous.aestronglyMeasurable).symm

end NHBandPoisson
