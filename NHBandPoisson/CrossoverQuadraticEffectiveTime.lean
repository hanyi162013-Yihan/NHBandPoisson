module

public import NHBandPoisson.CrossoverQuadraticFramePinnedKernelLimit

/-! The finite positive quadratic limit depends on the effective
Brownian time alone. The assertion includes its unnormalized mass. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Z[" k "]" => X[k]×C(unitInterval,ℝ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "B" => C(unitInterval,ℝ)

set_option maxHeartbeats 17000000 in
theorem exists_common_crossoverQuadraticFramePathMeasure_limit_of_effective_time
    {J : Type*} [Nonempty J] (q : J→ℕ→ℝ) (q₀ δ τ : J→ℝ)
    (hq₀ : ∀ i,0≤q₀ i) (hq₀' : ∀ i,q₀ i<1) (hδ : ∀ i,0<δ i) (hδ' : ∀ i,δ i≤1)
    (hq : ∀ i n,0≤q i n) (hBulk : ∀ i n,q i n≤1-δ i)
    (hQL : ∀ i,Tendsto (q i) atTop (𝓝 (q₀ i)))
    (l : J→ℕ→ℕ) (hL : ∀ i,Tendsto (l i) atTop atTop)
    (W : J→ℕ→ℝ) (hW : ∀ i n,0<W i n)
    (hτ : ∀ i,0<τ i) (hRatio : ∀ i,Tendsto (fun n ↦ (l i n+1:ℝ)/W i n) atTop (𝓝 (τ i)))
    {T : ℝ} (hTime : ∀ i,3*τ i/(2*(1-q₀ i))=T) (k : ℕ) :
    ∃ A : FiniteMeasure X[k+1],A≠0 ∧
      ∀ (i : J) (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l i n) (q i n) (W i n) univ<⊤),
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l i n) (q i n) (W i n) (hFin n))
        atTop (𝓝 A) := by
  have hFin (i : J) (j n : ℕ) :
      ginibreFrameQuadraticTangentMeasure j (l i n) (q i n) (W i n) univ<⊤ := by
    obtain ⟨C,hC,H⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le
      (H:=(l i n+1:ℝ)/W i n) (hδ i) (hδ' i) j
    exact (H (hq i n) (hBulk i n) (hW i n) le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)
  have hHalf (i : J) : 3*(τ i/2)/(2*(1-q₀ i))=T/2 := by
    rw [← hTime i]
    ring
  suffices ∃ A : FiniteMeasure X[k+1],A≠0 ∧ ∀ i,
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l i n) (q i n) (W i n) (hFin i k n))
        atTop (𝓝 A) by
    obtain ⟨A,hA,h⟩ := this
    exact ⟨A,hA,fun i _ ↦ h i⟩
  induction k with
  | zero =>
    let b (x : GinibreHermitianComponent 1→B) := (1/2:ℝ) • x (.inl 0)
    let G (x : B) := (crossoverRankOneLogVector x,crossoverRankOnePositivePath x)
    let A := (((crossoverHermitianComponentBridgeLaw 1 T).map b).map G)
    refine ⟨A.toFiniteMeasure,A.toFiniteMeasure_nonzero,fun i ↦ ?_⟩
    have h := tendsto_crossoverQuadraticRankOneStateLaw (q i) (hq₀ i) (hq₀' i) (hδ i) (hδ' i)
      (hq i) (hBulk i) (hQL i) (l i) (hL i) (W i) (hW i) (hτ i).le (hRatio i)
    change Tendsto (fun n ↦ crossoverQuadraticRankOneStateLaw (l i n) (q i n) (W i n)) atTop
      (𝓝 (((crossoverHermitianComponentBridgeLaw 1 (3*τ i/(2*(1-q₀ i)))).map b).map G)) at h
    rw [hTime i] at h
    exact ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto A).comp h).congr fun n ↦
      (crossoverQuadraticFramePathMeasure_rankOne (l i n) (q i n) (W i n) (hFin i 0 n)).symm
  | succ k ih =>
    obtain ⟨A₀,hA₀,hA⟩ := ih
    let j := k+1
    let w := crossoverTriangularShearWeight j
    let D (x : Z[j]) := (T/2) • crossoverBrownianShearIntegratedGram j (fun u ↦ w (x,u))
    let μ := A₀.normalize.prod ((crossoverBrownianBridgePathLaw T).map (fun b : B ↦ (1/2:ℝ) • b))
    have hStep (i : J) := exists_limit_crossoverQuadraticFramePathMeasure_succ_with_pinned_density k
      (q i) (hq₀ i) (hq₀' i) (hδ i) (hδ' i) (hq i) (hBulk i) (hQL i)
      (l i) (hL i) (W i) (hW i) (hτ i) (hRatio i) (hFin i) hA₀ (hA i)
    have hRep (i : J) :
        ∃ (F : Z[j]→ProbabilityMeasure V[j]) (A : FiniteMeasure X[k+2]),
          (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw j m (T/2) (fun u ↦ w (x,u)))
            atTop (𝓝 (F x))) ∧ A≠0 ∧
          Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure (k+1) (l i n) (q i n) (W i n) (hFin i (k+1) n))
            atTop (𝓝 A) ∧
          ∀ (φ : X[k+2]→ℝ≥0∞),Measurable φ →
            (∫⁻ x,φ x ∂(A:Measure X[k+2]))=
              (A₀.mass:ℝ≥0∞)*(∫⁻ x,ENNReal.ofReal
                (crossoverShearEndpointDensity (D x) 0/crossoverShearEndpointDensity ((T/2) • (1:R[j])) 0)*
                  (∫⁻ f,φ (crossoverQuadraticStateExtend j (x,f))
                    ∂(crossoverPathTerminalBridgeLaw (F x) 0:Measure V[j])) ∂(μ:Measure Z[j])) := by
      obtain ⟨F,A,hF,hMesh,hNe,hWk,h⟩ := hStep i
      refine ⟨F,A,?_,hNe,hWk,?_⟩
      · simpa only [hHalf i] using hMesh
      · intro φ hφ
        simpa only [hTime i,hHalf i] using h φ hφ
    let i₀ : J := Classical.choice inferInstance
    obtain ⟨F₀,A,hF₀,hNe,_,h₀⟩ := hRep i₀
    refine ⟨A,hNe,fun i ↦ ?_⟩
    obtain ⟨F,A',hF,_,hWk,h'⟩ := hRep i
    have heq : F=F₀ := funext fun x ↦ tendsto_nhds_unique (hF x) (hF₀ x)
    have hAeq : A'=A := by
      apply FiniteMeasure.toMeasure_injective
      apply Measure.ext
      intro s hs
      let f : X[k+2]→ℝ≥0∞ := s.indicator (fun _ ↦ 1)
      have hf : Measurable f := measurable_const.indicator hs
      have hR := h' f hf
      rw [heq] at hR
      have hI := hR.trans (h₀ f hf).symm
      simpa only [f,lintegral_indicator hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,one_mul] using hI
    rwa [hAeq] at hWk

end NHBandPoisson
