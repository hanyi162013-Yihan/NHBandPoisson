module

public import NHBandPoisson.CrossoverNormalizedQuadraticDriverLaw
public import NHBandPoisson.CrossoverMarkedReturnWeightedLimit
public import NHBandPoisson.CrossoverDriverWickActionFreeGridLimit

/-! Reading an observable with the recursive frame's return density
recovers its exact law under the normalized positive quadratic frame. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "D[" n "," j "]" => CrossoverHierarchicalFrameDrivers n j

def crossoverDriverReturnWeight (n j : ℕ) (q W : ℝ) (x : D[n,j]) : ℝ :=
  (ginibreFrameHierarchicalDensity n q W j
    (crossoverClosedDriverFrame (ginibreCyclicComplexRowCovariance n q W) x)).toReal

theorem measurable_crossoverDriverReturnWeight (n j : ℕ) (q W : ℝ) :
    Measurable (crossoverDriverReturnWeight n j q W) :=
  ((measurable_ginibreFrameHierarchicalDensity q W j).comp
    (measurable_fst.comp
      (measurable_crossoverHierarchicalFrameDriverReadout (ginibreCyclicComplexRowCovariance n q W) j))).ennreal_toReal

theorem ofReal_crossoverDriverReturnWeight (n j : ℕ) (q W : ℝ) (x : D[n,j]) :
    ENNReal.ofReal (crossoverDriverReturnWeight n j q W x) =
      ginibreFrameHierarchicalDensity n q W j
        (crossoverClosedDriverFrame (ginibreCyclicComplexRowCovariance n q W) x) :=
  ENNReal.ofReal_toReal (ginibreFrameHierarchicalDensity_ne_top q W j _)

def crossoverDriverReturnReadout {X : Type*} [MeasurableSpace X]
    {n j : ℕ} (q W : ℝ) (f : D[n,j] → X) : ProbabilityMeasure (X × ℝ) :=
  (crossoverHierarchicalFrameDriverProbability n q W j).map
    (fun x ↦ (f x, crossoverDriverReturnWeight n j q W x))

theorem exists_crossoverDriverReturnReadout_moment_bound
    {δ H : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (j p : ℕ) :
    ∃ C : ℝ, ∀ {X : Type*} [MeasurableSpace X]
      {n : ℕ} {q W : ℝ} (_hq : 0 ≤ q) (_hBulk : q ≤ 1 - δ) (_hW : 0 < W)
      (_hRatio : (n + 1 : ℝ) / W ≤ H) {f : D[n,j] → X} (_hf : Measurable f),
      let P := (crossoverDriverReturnReadout q W f : Measure (X × ℝ))
      Integrable (fun y : X × ℝ ↦ y.2 ^ p) P ∧ (∫ y : X × ℝ, y.2 ^ p ∂P) ≤ C := by
  obtain ⟨C, hC, hBound⟩ :=
    exists_lintegral_pow_ginibreFrameHierarchicalDensity_le_of_ratio_le (H := H) hδ hδ' j p
  refine ⟨C.toReal, ?_⟩
  intro X _ n q W hq hBulk hW hRatio f hf P
  let g (x : D[n,j]) := (f x, crossoverDriverReturnWeight n j q W x)
  have hg : Measurable g := hf.prodMk (measurable_crossoverDriverReturnWeight n j q W)
  let μ := crossoverHierarchicalFrameDriverLaw n q W j
  have hP : P = μ.map g := rfl
  have hPos : ∀ᵐ y : X × ℝ ∂P, 0 ≤ y.2 := by
    rw [hP]
    apply (ae_map_iff hg.aemeasurable (measurableSet_le measurable_const measurable_snd)).2
    exact ae_of_all _ (fun _ ↦ ENNReal.toReal_nonneg)
  apply integral_pow_and_integrable_crossoverQuadraticReturn P p hPos hC
  rw [hP, lintegral_map (measurable_snd.ennreal_ofReal.pow_const _) hg]
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hR := measurePreserving_crossoverClosedDriverFrame n j q W hK
  let d := ginibreFrameHierarchicalDensity n q W j
  simp only [g, ofReal_crossoverDriverReturnWeight]
  change (∫⁻ x, (d (crossoverClosedDriverFrame (ginibreCyclicComplexRowCovariance n q W) x)) ^ p ∂μ) ≤ C
  rw [hR.lintegral_comp ((measurable_ginibreFrameHierarchicalDensity q W j).pow_const p)]
  exact hBound hq hBulk hW hRatio

theorem toMeasure_normalize_crossoverDriverReturnReadout
    {X : Type*} [MeasurableSpace X] [Nonempty X] {q W δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ) (hW : 0 < W) (k n : ℕ)
    (hFin : ginibreFrameQuadraticTangentMeasure k n q W univ < ⊤)
    {f : D[n,k+1] → X} (hf : Measurable f)
    (hI : Integrable (Prod.snd : X × ℝ → ℝ) (crossoverDriverReturnReadout q W f : Measure (X × ℝ))) :
    ((crossoverFiniteReturnWeightedProjection (crossoverDriverReturnReadout q W f) hI).normalize : Measure X) =
      (crossoverNormalizedQuadraticDriverLaw k n q W hFin).map f := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let R := crossoverClosedDriverFrame (n := n) (k := k + 1) K
  let d := ginibreFrameHierarchicalDensity n q W (k + 1)
  let μ := crossoverHierarchicalFrameDriverLaw n q W (k + 1)
  let A := crossoverQuadraticFrameArrayMeasure k n q W hFin
  let g (x : D[n,k+1]) := (f x, crossoverDriverReturnWeight n (k + 1) q W x)
  let C := crossoverFiniteReturnWeightedProjection (crossoverDriverReturnReadout q W f) hI
  have hg : Measurable g := hf.prodMk (measurable_crossoverDriverReturnWeight n (k + 1) q W)
  have hC : (C : Measure X) = (μ.withDensity (d ∘ R)).map f := by
    change (((μ.map g).withDensity (fun p ↦ ENNReal.ofReal p.2)).map Prod.fst) = _
    rw [← crossover_map_withDensity_readout μ hg measurable_snd.ennreal_ofReal,
      Measure.map_map measurable_fst hg]
    exact congrArg (fun w : D[n,k+1] → ℝ≥0∞ ↦ (μ.withDensity w).map f)
      (funext (ofReal_crossoverDriverReturnWeight n (k + 1) q W))
  have hR := measurePreserving_crossoverClosedDriverFrame n (k + 1) q W
    (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hd : Measurable d := measurable_ginibreFrameHierarchicalDensity q W (k + 1)
  have hMap := map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical (k := k) (n := n) hq hδ hδ' hBulk hW
  have hMass : C.mass = A.mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, hC,
      Measure.map_apply hf MeasurableSet.univ, preimage_univ]
    have hμ := crossover_map_withDensity_readout μ hR.measurable hd
    rw [hR.map_eq] at hμ
    rw [← show ((μ.withDensity (d ∘ R)).map R) univ = (μ.withDensity (d ∘ R)) univ by
      rw [Measure.map_apply hR.measurable MeasurableSet.univ, preimage_univ], hμ]
    rw [← hMap, Measure.map_apply measurable_ginibreFrameQuadraticReadout MeasurableSet.univ, preimage_univ]
    rfl
  have hA := crossoverQuadraticFrameArrayMeasure_ne_zero k n q W hFin
  have hC₀ : C ≠ 0 := (FiniteMeasure.mass_nonzero_iff _).mp
    (hMass.symm ▸ (FiniteMeasure.mass_nonzero_iff _).mpr hA)
  change (C.normalize : Measure X) = (A.mass⁻¹ • μ.withDensity (d ∘ R)).map f
  rw [C.toMeasure_normalize_eq_of_nonzero hC₀, hMass, hC, Measure.map_smul _ hf.aemeasurable]

theorem tendsto_normalized_crossoverDriverReturnReadout_marked
    {M X : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty M] [Nonempty X]
    (k : ℕ) (l : ℕ → ℕ) (q W : ℕ → ℝ) {δ H : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hW : ∀ n, 0 < W n)
    (hRatio : ∀ᶠ n in atTop, (l n + 1 : ℝ) / W n ≤ H)
    (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (f : ∀ n, D[l n,k+1] → M × X) (hf : ∀ n, Measurable (f n))
    (G : ProbabilityMeasure M) (Q : ProbabilityMeasure (X × ℝ))
    (hQ : Integrable (Prod.snd : X × ℝ → ℝ) (Q : Measure (X × ℝ)))
    (hQ₀ : ∀ᵐ p : X × ℝ ∂(Q : Measure (X × ℝ)), 0 < p.2)
    (hLim : Tendsto (fun n ↦ crossoverDriverReturnReadout (q n) (W n) (f n)) atTop
      (𝓝 (crossoverMarkedReturnProduct G Q))) :
    ∃ V : ℕ → ProbabilityMeasure (M × X),
      (∀ n, (V n : Measure (M × X)) =
        (crossoverNormalizedQuadraticDriverLaw k (l n) (q n) (W n) (hFin n)).map (f n)) ∧
      Tendsto V atTop (𝓝 (G.prod (crossoverFiniteReturnWeightedProjection Q hQ).normalize)) := by
  let P n := crossoverDriverReturnReadout (q n) (W n) (f n)
  obtain ⟨C, hC⟩ := exists_crossoverDriverReturnReadout_moment_bound (H := H) hδ hδ' (k + 1) 2
  have h₂ : ∀ᶠ n in atTop, Integrable (fun x : (M × X) × ℝ ↦ x.2 ^ 2)
      (P n : Measure ((M × X) × ℝ)) ∧ (∫ x : (M × X) × ℝ, x.2 ^ 2 ∂(P n : Measure ((M × X) × ℝ))) ≤ C := by
    filter_upwards [hRatio] with n hn
    exact hC (hq n) (hBulk n) (hW n) hn (hf n)
  have hI (n : ℕ) : Integrable (Prod.snd : (M × X) × ℝ → ℝ) (P n : Measure ((M × X) × ℝ)) := by
    obtain ⟨_, h⟩ := exists_crossoverDriverReturnReadout_moment_bound
      (H := (l n + 1 : ℝ) / W n) hδ hδ' (k + 1) 1
    simpa only [pow_one] using (h (hq n) (hBulk n) (hW n) le_rfl (hf n)).1
  have hP₀ (n : ℕ) : ∀ᵐ p : (M × X) × ℝ ∂(P n : Measure ((M × X) × ℝ)), 0 ≤ p.2 := by
    change ∀ᵐ p : (M × X) × ℝ ∂(crossoverHierarchicalFrameDriverLaw (l n) (q n) (W n) (k + 1)).map
      (fun x ↦ (f n x, crossoverDriverReturnWeight (l n) (k + 1) (q n) (W n) x)), 0 ≤ p.2
    apply (ae_map_iff ((hf n).prodMk (measurable_crossoverDriverReturnWeight _ _ _ _)).aemeasurable
      (measurableSet_le measurable_const measurable_snd)).2
    exact ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  refine ⟨fun n ↦ (crossoverFiniteReturnWeightedProjection (P n) (hI n)).normalize, ?_, ?_⟩
  · exact fun n ↦ toMeasure_normalize_crossoverDriverReturnReadout (hq n) hδ hδ' (hBulk n)
      (hW n) k (l n) (hFin n) (hf n) (hI n)
  · exact tendsto_normalize_crossoverFiniteReturnWeightedProjection_markedProduct G Q hLim h₂ hI hP₀ hQ hQ₀

end NHBandPoisson
