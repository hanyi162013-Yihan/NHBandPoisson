module

public import CrossoverBulkDiskCalibration
public import NHBandPoisson.CrossoverWindowComparison

/-! The divided-density shape at a moving center determines the
normalized densities and the limiting configuration in every window. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

def crossoverBulkSpectralLaw (l k : ℕ) (a : ℂ) : ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (matrixLaw (1+k) (l+1)) (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) a

theorem crossoverBulkSpectralLaw_map_restrict (l k : ℕ) (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    (crossoverBulkSpectralLaw l k a:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B) =
      (bandWindowStateLaw (matrixLaw (1+k) (l+1)) (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) a B).map
        FinitePlanarPoisson.configuration := by
  let s := Real.sqrt ((l+1:ℝ)*(1+k:ℕ))
  rw [bandWindowStateLaw_map_configuration _ _ _ hB]
  change ((matrixLaw (1+k) (l+1)).map
    (PlanarVagueMeasure.ofFinite ∘ fun A j ↦ (s:ℂ)*(orderedEigenvalues A j-a))).map
      (fun p ↦ p.restrict B)=_
  rw [Measure.map_map (PlanarVagueMeasure.measurable_restrict hB)
    (PlanarVagueMeasure.continuous_ofFinite.measurable.comp (measurable_scaledBandEigenvalues s a))]
  rfl

set_option maxHeartbeats 8500000 in
theorem tendsto_crossoverBulk_window_of_factorialShape
    {σ : ℝ} (hσ : 0<σ) (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop) (a : ℕ→ℂ)
    (hShape : ∀ j,TendstoLocallyUniformly
      (fun n ↦ crossoverBulkFiniteFactorialDensity (l n) (k n) (j+1) (a n))
      (crossoverCenterCanonicalFactorialDensity j hσ) atTop)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    Tendsto (fun n ↦ tvDist
      ((crossoverBulkSpectralLaw (l n) (k n) (a n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((crossoverCenterPointProcessLaw hσ:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  obtain ⟨L,hL,_,hA⟩ := exists_crossoverCenterIntensitySchedule hσ
  obtain ⟨r,hr⟩ := hBound.subset_closedBall (0:ℂ)
  let s n := Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ))
  let t n := Real.sqrt ((L n+1:ℝ)*(1+n:ℕ))
  let μ n := bandWindowStateLaw (matrixLaw (1+k n) (l n+1)) (s n) (a n) B
  let ν n := bandWindowStateLaw (matrixLaw (1+n) (L n+1)) (t n) 0 B
  let F n j := crossoverBulkFiniteFactorialDensity (l n) (k n) j (a n)
  let G n := crossoverCenterWindowFiniteDensityFamily (L n) (1+n)
  let Q := crossoverCenterWindowCanonicalDensityFamily hσ
  let ρ := (volume:Measure ℂ).restrict B
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ bandWindowStateLaw_isProbabilityMeasure _ _ _ hB
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ bandWindowStateLaw_isProbabilityMeasure _ _ _ hB
  obtain ⟨hG,hQ,hG₁,C,hCount⟩ := crossoverCenterWindowFactorialData L id hL tendsto_id hσ hA hB hBound
  have hF (j : ℕ) (_ : 0<j) : ∀ᶠ n in atTop,HasWindowFactorialDensityAt (μ n) ρ j (F n j) := by
    filter_upwards [hk.eventually_ge_atTop j] with n hn
    have h := bandSpectralFactorialIntensity_eq_withDensity_crossoverBulk
      (l n) (k n) j (a n) (hn.trans (Nat.le_add_left _ _))
    exact bandWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity _ _ _ hB (F n j)
      (measurable_crossoverBulkFiniteFactorialDensity _ _ _ _)
      (crossoverBulkFiniteFactorialDensity_nonneg _ _ _ _) h
  have hF₁ (j : ℕ) (hj : 0<j) :
      Tendsto (fun n ↦ ∫ x,|F n j x-Q j x| ∂windowTupleMeasure ρ j) atTop (𝓝 0) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    let K := windowTupleSet (closedBall (0:ℂ) r) (j+1)
    let ψ := windowTupleMeasure ρ (j+1)
    have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
    have hSub : windowTupleSet B (j+1)⊆K := fun _ hx i hi ↦ hr (hx i hi)
    let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
      (isCompact_closedBall (0:ℂ) r).measure_lt_top.ne (measure_mono hr))
    let : IsFiniteMeasure ψ := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin (j+1) ↦ ρ)))
    have hAK : ∀ᵐ ξ ∂ψ,ξ∈K := by
      change ∀ᵐ ξ ∂windowTupleMeasure (volume.restrict B) (j+1),ξ∈K
      rw [windowTupleMeasure_restrict_volume]
      exact (ae_restrict_mem (measurableSet_windowTupleSet hB (j+1))).mono fun ξ hξ ↦ hSub hξ
    have hU := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformly_iff_forall_isCompact.mp (hShape j)) K hK)
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := ε/(ψ.real univ+1)
    have hδ : 0<δ := div_pos hε (by have := measureReal_nonneg (μ:=ψ) (s:=univ); linarith)
    filter_upwards [hU δ hδ] with n hn
    have hBd : ‖∫ x,|F n (j+1) x-Q (j+1) x| ∂ψ‖≤δ*ψ.real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [hAK] with x hx
      have hu := hn x hx
      change dist (Q (j+1) x) (F n (j+1) x)<δ at hu
      rw [dist_comm,Real.dist_eq] at hu
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hu.le
    rw [Real.dist_eq,sub_zero,← Real.norm_eq_abs]
    refine hBd.trans_lt ?_
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by have := measureReal_nonneg (μ:=ψ) (s:=univ); linarith)]
    nlinarith
  have hNear := tendsto_tvDist_windowConfiguration_of_common_factorialLimits ρ μ ν F G Q hF hG hQ hF₁ hG₁ hCount
  let P n := (μ n).map FinitePlanarPoisson.configuration
  let Qₙ n := (ν n).map FinitePlanarPoisson.configuration
  let Q₀ := (crossoverCenterPointProcessLaw hσ:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)
  have hCtr : Tendsto (fun n ↦ tvDist (Qₙ n) Q₀) atTop (𝓝 0) := by
    have h := ((isCrossoverCenterPointProcessLaw hσ) L id hL tendsto_id hA).2 hB hBound
    simpa only [crossoverCenterSpectralLaw_map_restrict _ _ hB,id_eq,Qₙ,ν,t,Q₀] using h
  have h : Tendsto (fun n ↦ tvDist (P n) Q₀) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hNear.add hCtr) (.of_forall fun _ ↦ tvDist_nonneg) ?_
    exact .of_forall fun n ↦ tvDist_triangle (P n) (Qₙ n) Q₀
  simpa only [crossoverBulkSpectralLaw_map_restrict _ _ _ hB,P,μ,s,Q₀] using h

theorem crossover_bulk_divided_and_window_of_dividedShape
    {τ : ℝ} (hτ : 0<τ)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1)
    (hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀))
    (hσ : 0<τ/(1-‖a₀‖^2))
    (θ : ℕ→ℝ) (hθ₀ : θ 0=1) (hθ : ∀ j,0≤θ (j+1))
    (hShape : ∀ j,TendstoLocallyUniformly
      (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ θ (j+1)*(crossoverCenterCanonicalLimit j hσ x).re) atTop) :
    (∀ j,TendstoLocallyUniformly (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re) atTop) ∧
    (∀ {B : Set ℂ},MeasurableSet B → Bornology.IsBounded B → Tendsto (fun n ↦ tvDist
      ((crossoverBulkSpectralLaw (l n) (k n) (a n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
      ((crossoverCenterPointProcessLaw hσ:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0)) := by
  have hθ₁ := crossover_bulkMultipliers_eq_one_of_factorialShape hτ hσ l k hl hk hLen hA a a₀ ha₀ ha θ hθ₀ hθ
    (fun j ↦ tendstoLocallyUniformly_crossoverBulkFiniteFactorialDensity_of_divided hσ l k a j (θ (j+1)) (hShape j))
  have hD (j : ℕ) : TendstoLocallyUniformly
      (fun n ↦ crossoverBulkFiniteDividedDensity (l n) (k n) (j+1) (a n))
      (fun x ↦ (crossoverCenterCanonicalLimit j hσ x).re) atTop := by
    simpa only [hθ₁,one_mul] using hShape j
  refine ⟨hD,?_⟩
  intro B hB hBd
  refine tendsto_crossoverBulk_window_of_factorialShape hσ l k hk a (fun j ↦ ?_) hB hBd
  simpa only [one_mul] using tendstoLocallyUniformly_crossoverBulkFiniteFactorialDensity_of_divided hσ
    l k a j 1 (by simpa only [one_mul] using hD j)

end NHBandPoisson
