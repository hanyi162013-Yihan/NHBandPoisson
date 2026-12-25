module

public import NHBandPoisson.CrossoverShearFiberLimit
public import NHBandPoisson.CrossoverShearFiberEndpoint
public import NHBandPoisson.CrossoverShearFiberMoments
public import NHBandPoisson.CrossoverBrownianShearMoments

/-! The continuous triangular shear limit retains its terminal Gaussian
conditioning and return-density factor jointly with the preceding paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "S[" k "]" => C(unitInterval,R[k])
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "H[" k "]" => (I[k]→C(unitInterval,ℝ))

private theorem exists_crossoverTriangularWeight_diagonal_lower {k : ℕ} (hk : 0<k)
    (w : unitInterval→M[k]) (hw : Continuous w) (hPos : ∀ u i,0<(w u i i).re) :
    ∃ γ>0,∀ u i,γ≤(w u i i).re := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hCoordinate (i : Fin k) : ∃ γ>0,∀ u,γ≤(w u i i).re := by
    have hE : Continuous (fun A : M[k] ↦ A i i) := (continuous_apply i).comp (continuous_apply i)
    have h : ContinuousOn (fun u : unitInterval ↦ (w u i i).re) univ :=
      (Complex.continuous_re.comp (hE.comp hw)).continuousOn
    obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set unitInterval).Nonempty) h
    exact ⟨_,hPos u i,fun v ↦ hu (mem_univ v)⟩
  choose d hd hLower using hCoordinate
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  exact ⟨d i,hd i,fun u j ↦ (hi j (Finset.mem_univ j)).trans (hLower j u)⟩

set_option maxHeartbeats 7600000 in
theorem exists_crossoverCyclicComplexShear_fiber_covariance
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (hk : 0<k) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (hTri : ∀ x u,(w (x,u)).IsLowerTriangular) (hPos : ∀ x u i,0<(w (x,u) i i).re)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let P (n : ℕ) (x : X) := crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n)
      (fun u ↦ w (x,u))
    let C (n : ℕ) (x : X) := crossoverMatrixRowEndpointCrossMoment (P n x)
    ∃ P₀ : X→ProbabilityMeasure V[k],Continuous P₀ ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u))) atTop (𝓝 (P₀ x))) ∧
      let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
      (∀ n,Measurable (C n)) ∧ Continuous C₀ ∧ (∀ x,((C₀ x) 1).PosDef) ∧
      (∀ (ψ : ℕ→ℕ),Tendsto ψ atTop atTop → ∀ {x : ℕ→X} {x₀ : X},
        Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ C (ψ n) (x n)) atTop (𝓝 (C₀ x₀))) := by
  intro t P C
  let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
    ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
  let T (n : ℕ) (p : X×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
    (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
  obtain ⟨P₀,hP₀,hMesh,hFiber⟩ := exists_crossoverCyclicComplexShear_fiber_limit
    k w hw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
  let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
  have hRatioBound : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤τ+1 :=
    (hRatio.eventually_lt_const (by linarith)).mono fun _ h ↦ h.le
  have hFour (K : Set X) (hK : IsCompact K) : ∃ B,∀ᶠ n in atTop,∀ x∈K,
      Integrable (fun y : V[k] ↦ ‖y‖^4) (P n x:Measure V[k]) ∧
      (∫ y : V[k],‖y‖^4 ∂(P n x:Measure V[k]))≤B :=
    eventually_crossoverCyclicComplexShear_fiber_fourth_on_compact k hδ hK w hw l q W hq hBulk hW hRatioBound
  have hFour₀ (K : Set X) (hK : IsCompact K) : ∃ B,∀ x∈K,
      Integrable (fun y : V[k] ↦ ‖y‖^4) (P₀ x:Measure V[k]) ∧
      (∫ y : V[k],‖y‖^4 ∂(P₀ x:Measure V[k]))≤B := by
    obtain ⟨B,hB⟩ := hFour K hK
    refine ⟨B,fun x hx ↦ integrable_norm_fourth_of_weak_uniform_bound
      (hFiber id tendsto_id (tendsto_const_nhds (x:=x))) (hB.mono fun n hn ↦ hn x hx)⟩
  have hCov₀ : Continuous C₀ := by
    apply continuous_iff_seqContinuous.mpr
    intro x x₀ hx
    obtain ⟨B,hB⟩ := hFour₀ _ hx.isCompact_insert_range
    exact tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth ((hP₀.tendsto x₀).comp hx)
      (Eventually.of_forall fun n ↦ hB _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
  have hCovSeq (ψ : ℕ→ℕ) (hψ : Tendsto ψ atTop atTop) {x : ℕ→X} {x₀ : X}
      (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun n ↦ C (ψ n) (x n)) atTop (𝓝 (C₀ x₀)) := by
    obtain ⟨B,hB⟩ := hFour _ hx.isCompact_insert_range
    exact tendsto_crossoverShearEndpointCrossMoment_of_bounded_fourth (hFiber ψ hψ hx)
      ((hψ.eventually hB).mono fun n hn ↦ hn _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
  have hCov (n : ℕ) : Measurable (C n) := by
    have hWgt : Continuous (fun p : X×D[k,l n] ↦ fun i : Fin (l n+1) ↦
      gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) := by
      refine continuous_pi fun i ↦ continuous_gaussianComplexMatrixRealification.comp ?_
      exact continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const))
    apply measurable_crossoverShearConditionalCovariance (ν n) (fun p ↦ (T n p).2)
    exact (continuous_crossoverGaussianBlockPrefixPath_joint.comp (hWgt.prodMk continuous_snd)).measurable
  have ht : 0<t := by unfold t; positivity
  obtain ⟨B,_,hB⟩ := exists_crossoverBrownianShearMesh_path_fourth_le k ht
  have hEnd (x : X) : ((C₀ x) 1).PosDef := by
    obtain ⟨M,hM,hWgt⟩ := exists_crossoverWeightNorm_bound_on_compact k (isCompact_singleton (x:=x)) w hw
    have hWgt' (u : unitInterval) : ‖w (x,u)‖≤M := hWgt x (Set.mem_singleton x) u
    have hWCont := hw.comp (continuous_const.prodMk continuous_id : Continuous (fun u : unitInterval ↦ (x,u)))
    obtain ⟨γ,hγ,hγle⟩ := exists_crossoverTriangularWeight_diagonal_lower hk _ hWCont (hPos x)
    exact crossoverBrownianShearFiber_endpoint_posDef ht hγ _ (hTri x) hγle hWgt' (hMesh x)
      ⟨_,Eventually.of_forall (hB hM _ hWgt')⟩
  exact ⟨P₀,hP₀,hMesh,hCov,hCov₀,hEnd,hCovSeq⟩

set_option maxHeartbeats 7600000 in
theorem exists_tendsto_crossoverCyclicComplexContinuousShearConditionedLaw_with_covariance
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (hTri : ∀ x u,(w (x,u)).IsLowerTriangular) (hPos : ∀ x u i,0<(w (x,u) i i).re)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (A : ℕ→R[k]) {A₀ : R[k]} (hA : Tendsto A atTop (𝓝 A₀)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let P (n : ℕ) (x : X) := crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n)
      (fun u ↦ w (x,u))
    let C (n : ℕ) (x : X) := crossoverMatrixRowEndpointCrossMoment (P n x)
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let T (n : ℕ) (p : X×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    let F (A : R[k]) (B : S[k]) (f : V[k]) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient B) f,
        crossoverGaussianReturnDensityRatio A (B 1))
    ∃ (G : X×H[k]→X×V[k]) (P₀ : X→ProbabilityMeasure V[k]),Measurable G ∧ Continuous P₀ ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u))) atTop (𝓝 (P₀ x))) ∧
      let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
      (∀ n,Measurable (C n)) ∧ Continuous C₀ ∧
      (∀ x,((C₀ x) 1).PosDef) ∧
      Tendsto (fun n ↦ (((μ n).prod (ν n)).map (T n)).map
        (fun x ↦ (x.1,F (A n) (C n x.1) x.2))) atTop
        (𝓝 (((μ₀.prod Q).map G).map (fun x ↦ (x.1,F A₀ (C₀ x.1) x.2)))) := by
  intro t P C Q ν T F
  obtain ⟨P₀,hP₀,hMesh,hCov,hCov₀,hEnd,hCovSeq⟩ :=
    exists_crossoverCyclicComplexShear_fiber_covariance k hk w hw hTri hPos
      q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  obtain ⟨G,hG,_,hJoint⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw
    k μ hμ w hw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
  let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
  refine ⟨G,P₀,hG,hP₀,hMesh,hCov,hCov₀,hEnd,?_⟩
  exact tendsto_crossoverJointShearConditioning _ hJoint C C₀ hCov hCov₀ hCovSeq
    (fun x ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hEnd x).isUnit) A hA

set_option maxHeartbeats 8000000 in
theorem exists_tendsto_crossoverCyclicComplexContinuousShearConditionedLaw
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (hk : 0<k) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (hTri : ∀ x u,(w (x,u)).IsLowerTriangular) (hPos : ∀ x u i,0<(w (x,u) i i).re)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (A : ℕ→R[k]) {A₀ : R[k]} (hA : Tendsto A atTop (𝓝 A₀)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let P (n : ℕ) (x : X) := crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n)
      (fun u ↦ w (x,u))
    let C (n : ℕ) (x : X) := crossoverMatrixRowEndpointCrossMoment (P n x)
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let T (n : ℕ) (p : X×D[k,l n]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint (l n) i.castSucc))ᴴ) p.2)
    let F (A : R[k]) (B : S[k]) (f : V[k]) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient B) f,
        crossoverGaussianReturnDensityRatio A (B 1))
    ∃ (G : X×H[k]→X×V[k]) (P₀ : X→ProbabilityMeasure V[k]),Measurable G ∧ Continuous P₀ ∧
      (∀ x,Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m t (fun u ↦ w (x,u))) atTop (𝓝 (P₀ x))) ∧
      let C₀ (x : X) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
      (∀ x,((C₀ x) 1).PosDef) ∧
      Tendsto (fun n ↦ (((μ n).prod (ν n)).map (T n)).map
        (fun x ↦ (x.1,F (A n) (C n x.1) x.2))) atTop
        (𝓝 (((μ₀.prod Q).map G).map (fun x ↦ (x.1,F A₀ (C₀ x.1) x.2)))) := by
  intro t P C Q ν T F
  obtain ⟨G,P₀,hG,hP₀,hMesh,_,_,hEnd,h⟩ :=
    exists_tendsto_crossoverCyclicComplexContinuousShearConditionedLaw_with_covariance
      k hk μ hμ w hw hTri hPos q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio A hA
  exact ⟨G,P₀,hG,hP₀,hMesh,hEnd,h⟩

end NHBandPoisson
