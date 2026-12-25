module

public import NHBandPoisson.CrossoverCompactHeatChartConvergence
public import NHBandPoisson.GinibreSpectralHeatLogMoments
public import NHBandPoisson.GinibreMatrixHeatEnergy
public import NHBandPoisson.NormalizedDensityTotalVariationLimit

/-! A clipped step logarithm of the compact heat kernel, in
standardized Frobenius coordinates, converges in total variation to
the standard vector Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

def crossoverCompactStandardizedLog (ζ : G→M) (t : ℝ) (u : G) : V :=
  fun p ↦ ginibreHermitianCoordinateReadout k (ζ u) p/
    (crossoverCompactFrobeniusWeight p*Real.sqrt t)

theorem measurable_crossoverCompactStandardizedLog (ζ : G→M) (hζ : Measurable ζ) (t : ℝ) :
    Measurable (crossoverCompactStandardizedLog ζ t) :=
  measurable_pi_iff.mpr fun p ↦
    (((continuous_apply p).comp (ginibreHermitianCoordinateReadout k).continuous).measurable.comp
      hζ).div_const _

private theorem tendsto_tvDist_of_density_submeasure {Y : Type*} [MeasurableSpace Y]
    (γ : Measure Y) [IsProbabilityMeasure γ] (P : ℕ→Measure Y)
    (hP : ∀ n, IsProbabilityMeasure (P n)) (D : ℕ→Y→ℝ≥0∞)
    (hD : ∀ n,Measurable (D n))
    (hSub : ∀ n,γ.withDensity (D n)≤P n)
    (hPoint : ∀ x,Tendsto (fun n ↦ D n x) atTop (𝓝 1)) :
    Tendsto (fun n ↦ tvDist (P n) γ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : Y) := min (D n x) 1
  let A (n : ℕ) := γ.withDensity (F n)
  have hA₁ (n : ℕ) : A n≤γ.withDensity (D n) :=
    withDensity_mono (ae_of_all _ fun x ↦ min_le_left ..)
  have hA₂ (n : ℕ) : A n≤γ := by
    exact (withDensity_mono (ae_of_all γ fun x ↦ min_le_right (D n x) (1:ℝ≥0∞))).trans_eq
      withDensity_one
  have hT : Tendsto (fun n ↦ ∫⁻ x,F n x ∂γ) atTop (𝓝 (1:ℝ≥0∞)) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := γ) (fun _ ↦ (1:ℝ≥0∞))
      (Eventually.of_forall fun n ↦ (hD n).min measurable_const)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ min_le_right (D n x) (1:ℝ≥0∞))
      (by simp)
      (ae_of_all _ fun x ↦ by
        have h' := (hPoint x).min (tendsto_const_nhds (x := (1:ℝ≥0∞)))
        simpa only [min_self] using h')
    simpa only [lintegral_const,measure_univ,mul_one] using h
  have hR : Tendsto (fun n ↦ (A n).real univ) atTop (𝓝 1) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hT
    rw [ENNReal.toReal_one] at h
    refine h.congr fun n ↦ ?_
    change (∫⁻ x,F n x ∂γ).toReal=(A n).real univ
    rw [measureReal_def,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hBound := (hR.const_sub 1).const_mul (2:ℝ)
  simp only [sub_self,mul_zero] at hBound
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hBound
  let : IsProbabilityMeasure (P n) := hP n
  let : IsFiniteMeasure (A n) := isFiniteMeasure_of_le γ (hA₂ n)
  have hh := tvDist_triangle (P n) (A n) γ
  rw [tvDist_of_ge ((hA₁ n).trans (hSub n)),tvDist_of_le (hA₂ n),
    show (P n).real univ=1 from probReal_univ,show γ.real univ=1 from probReal_univ] at hh
  exact hh.trans_eq (by ring)

set_option maxHeartbeats 7700000 in
theorem exists_tendsto_tvDist_crossoverCompactStandardizedHeatLog (k : ℕ) (hk : 0<k)
    {δ s : ℝ} (hδ : 0<δ) (hs : 0<s) :
    ∃ (ε : ℝ) (ζ : ComplexUnitary (Fin k)→Matrix (Fin k) (Fin k) ℂ),
      0<ε ∧ ε≤δ ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε →
        ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (t : ℕ→ℝ), (∀ n,0<t n) → Tendsto t atTop (𝓝 0) →
        let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
        let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
        Tendsto (fun n ↦ tvDist ((η n).map (crossoverCompactStandardizedLog ζ (t n))) γ) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBd,hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δ s hδ hs
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBd,?_,?_⟩
  · intro j hj
    obtain ⟨C,hC,H⟩ := hMom j hj
    exact ⟨C,hC,fun t ht ht₁ ↦ (H t ht ht₁).2⟩
  intro t ht hLim η γ
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_ginibreHermitianCoordinateExp_leftInverse (k:=k))
  obtain ⟨ε₀,hε₀,hChart⟩ := exists_lintegral_crossoverCompactHeatStep_eq_gaussian_chart k
  let ρ := min ε₀ (min (r^2) (min ε (Real.pi^2)))
  have hρ : 0<ρ := lt_min hε₀ (lt_min (sq_pos_of_pos hr) (lt_min hε (sq_pos_of_pos Real.pi_pos)))
  let D (n : ℕ) (x : Fin k×Fin k→ℝ) := ENNReal.ofReal (crossoverCompactHeatGaussianChart (t n) ρ x)
  let P (n : ℕ) := (η n).map (crossoverCompactStandardizedLog ζ (t n))
  have hP (n : ℕ) : IsProbabilityMeasure (P n) := by
    let : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_crossoverCompactStandardizedLog ζ hζ _).aemeasurable).mpr inferInstance
  have hD (n : ℕ) : Measurable (D n) := (measurable_crossoverCompactHeatGaussianChart _ _).ennreal_ofReal
  have hPoint (x : Fin k×Fin k→ℝ) : Tendsto (fun n ↦ D n x) atTop (𝓝 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_crossoverCompactHeatGaussianChart ρ hρ t (Eventually.of_forall ht) hLim x)
    simpa only [Function.comp_def,ENNReal.ofReal_one] using h
  refine tendsto_tvDist_of_density_submeasure γ P hP D hD (fun n ↦ ?_) hPoint
  let τ := t n
  let A := {x : Fin k×Fin k→ℝ | τ*(∑ p,x p^2)<ρ}
  let e := ginibreHermitianCoordinateExp ∘ crossoverCompactHeatCoordinates (k:=k) τ
  let F := crossoverCompactStandardizedLog ζ τ
  have hF : Measurable F := measurable_crossoverCompactStandardizedLog ζ hζ _
  have hA : MeasurableSet A := by
    have h : Continuous (fun x : Fin k×Fin k→ℝ ↦ τ*(∑ p,x p^2)) := by fun_prop
    exact measurableSet_lt h.measurable measurable_const
  obtain ⟨hIm,_,H⟩ := hChart ρ (min_le_left _ _) τ (ht n)
  have hInv (x : Fin k×Fin k→ℝ) (hx : x∈A) : F (e x)=x := by
    let y := crossoverCompactHeatCoordinates τ x
    let X := ginibreHermitianCoordinateMap k y
    let u := ginibreHermitianCoordinateExp y
    have hHS : ginibreHilbertSchmidtSq X=τ*(∑ p,x p^2) :=
      ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates (ht n) x
    have hX : X.IsHermitian := by
      dsimp only [X]
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates y
    have hU : u.val=ginibreMatrixExponential (Complex.I • X) := by
      rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
    have hRr : τ*(∑ p,x p^2)<r^2 :=
      (show τ*(∑ p,x p^2)<ρ from hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy : y∈Metric.ball 0 r := by
      rw [Metric.mem_ball,dist_zero_right]
      have hS : 0≤(∑ p,x p^2) := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
      have h := pow_le_pow_left₀ (norm_nonneg y) (norm_crossoverCompactHeatCoordinates_le τ x) 2
      rw [mul_pow,Real.sq_sqrt (ht n).le,Real.sq_sqrt hS] at h
      by_contra! hh
      exact hRr.not_ge ((pow_le_pow_left₀ hr.le hh 2).trans h)
    have hE : ginibreAngularStepEnergy u≤ginibreHilbertSchmidtSq X :=
      (ginibreAngularStepEnergy_hermitian_exponential_bounds X hX u hU
        (hHS.symm ▸ (show τ*(∑ p,x p^2)<ρ from hx).le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))).2
    have hεU : ginibreAngularStepEnergy u<ε :=
      (hE.trans_eq hHS).trans_lt ((show τ*(∑ p,x p^2)<ρ from hx).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hRead : ginibreHermitianCoordinateReadout k (ζ u)=y := by
      rw [(hExp u hεU).1]
      exact hR y hy
    funext p
    change ginibreHermitianCoordinateReadout k (ζ u) p/
      (crossoverCompactFrobeniusWeight p*Real.sqrt τ)=x p
    rw [hRead]
    unfold y crossoverCompactHeatCoordinates
    rw [← mul_assoc,mul_comm _ (x p),mul_div_cancel_right₀ _
      (mul_pos (crossoverCompactFrobeniusWeight_pos p) (Real.sqrt_pos.mpr (ht n))).ne']
  have hMap : ((η n).restrict (e '' A)).map F = γ.withDensity (D n) := by
    apply Measure.ext
    intro S hS
    let B := F ⁻¹' S
    have hB : MeasurableSet B := hF hS
    let g := B.indicator (fun _ : ComplexUnitary (Fin k) ↦ (1:ℝ≥0∞))
    have hg : Measurable g := measurable_const.indicator hB
    have hRead := H g hg
    change (∫⁻ u,g u ∂(η n).restrict (e '' A))=∫⁻ x in A,
      ENNReal.ofReal (crossoverCompactHeatGaussianDensity τ x)*g (e x) ∂γ at hRead
    have hL : (∫⁻ u,g u ∂(η n).restrict (e '' A))=((η n).restrict (e '' A)) B := by
      dsimp only [g]
      rw [lintegral_indicator hB,lintegral_const,one_mul,Measure.restrict_apply_univ]
    rw [Measure.map_apply hF hS,withDensity_apply _ hS,← hL,hRead]
    rw [← lintegral_indicator hA,← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x∈A
    · have h : e x ∈ B ↔ x∈S := by change F (e x)∈S ↔ _; rw [hInv x hx]
      rw [indicator_of_mem hx]
      by_cases hs : x∈S
      · rw [indicator_of_mem hs]
        have hD' : D n x=ENNReal.ofReal (crossoverCompactHeatGaussianDensity τ x) :=
          congrArg ENNReal.ofReal (ite_eq_left (show t n*(∑ p,x p^2)<ρ from hx))
        simp only [g,indicator_of_mem (h.mpr hs),mul_one,hD']
      · rw [indicator_of_notMem hs]
        rw [show g (e x)=0 from indicator_of_notMem (fun hx' ↦ hs (h.mp hx')) _,mul_zero]
    · rw [indicator_of_notMem hx]
      have hDx : D n x=0 := by
        change ENNReal.ofReal (if t n*(∑ p,x p^2)<ρ then _ else 0)=0
        rw [ite_eq_right (show ¬ t n*(∑ p,x p^2)<ρ from hx),ENNReal.ofReal_zero]
      by_cases hs : x∈S
      · rw [indicator_of_mem hs,hDx]
      · rw [indicator_of_notMem hs]
  rw [← hMap]
  exact Measure.map_mono (Measure.restrict_le_self) hF

end NHBandPoisson
