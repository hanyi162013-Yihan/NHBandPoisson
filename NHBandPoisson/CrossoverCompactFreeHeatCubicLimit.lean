module

public import NHBandPoisson.CrossoverCompactCubicNormalization
public import NHBandPoisson.CrossoverCompactCyclicARWickVariance
public import NHBandPoisson.CrossoverCompactWickOpenGridProduct
public import NHBandPoisson.CrossoverCompactGaugeConvergence
public import NHBandPoisson.IndependentEntryGroups

/-! The scaled compact linear-filter cubic converges to its Gaussian
limit under the free heat increments at each positive critical ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k L : ℕ}
local notation "I[" j "]" => Fin j×Fin j
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

theorem continuous_crossoverCompactLinearCubicPhase (q W : ℝ) :
    Continuous (crossoverCompactLinearCubicPhase (k:=k) (L:=L) q W) := by
  unfold crossoverCompactLinearCubicPhase ginibreCyclicLinearFilterInverse ginibreCyclicGeometricSum
    ginibreAngularLogCubic ginibreAngularDevLinear ginibreAngularDevQuadratic ginibreAngularDevCubic Matrix.trace
  dsimp only [Matrix.diag]
  fun_prop

theorem measurable_crossoverCompactLinearCubicPhase (q W : ℝ) :
    Measurable (crossoverCompactLinearCubicPhase (k:=k) (L:=L) q W) := by
  let : BorelSpace (Fin L→M[k]) := inferInstanceAs (BorelSpace (Fin L→Fin k→Fin k→ℂ))
  exact (continuous_crossoverCompactLinearCubicPhase (k:=k) (L:=L) q W).measurable

theorem exists_crossoverCompactCriticalStepBounds {δ τ : ℝ} (hδ : 0<δ)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ)) :
    ∃ A>0,∃ B>0, (∀ᶠ n in atTop,(L n:ℝ)*t n≤A) ∧
      ∀ᶠ n in atTop,0<L n ∧ 0≤q n ∧ q n≤1-δ ∧ 0≤W n ∧ W n*t n≤B := by
  let B := 3/(2*δ)
  let A := (|τ| + 1)*B
  have hB : 0<B := by unfold B; positivity
  have hA : 0<A := mul_pos (by positivity) hB
  have hWt : ∀ᶠ n in atTop,W n*t n≤B := by
    filter_upwards [hScale,hBulk] with n hn hqn
    have h : 1≤2*(1-q n)/3*B := by
      have hEq : 2*(1-q n)/3*B=(1-q n)/δ := by dsimp only [B]; ring
      rw [hEq,le_div_iff₀ hδ,one_mul]
      linarith only [hqn.2]
    have hc : 0<2*(1-q n)/3 := by linarith only [hqn.2,hδ]
    apply le_of_mul_le_mul_left _ hc
    calc
      _ = 1 := by nlinarith only [hn]
      _ ≤ _ := h
  have hAL : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A := by
    have hBound := hRatio.eventually_le_const (show τ < |τ| + 1 by linarith only [le_abs_self τ])
    filter_upwards [hBound,hWt] with n hn hw
    have h : (L n:ℝ)*t n=((L n:ℝ)/W n)*(W n*t n) := by field_simp [(hW n).ne']
    rw [h]
    exact (mul_le_mul_of_nonneg_right hn (mul_nonneg (hW n).le (ht n).le)).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have hPos : ∀ᶠ n in atTop,0<L n := hL.eventually_ge_atTop 1
  have hAll : ∀ᶠ n in atTop,0<L n ∧ 0≤q n ∧ q n≤1-δ ∧ 0≤W n ∧ W n*t n≤B := by
    filter_upwards [hPos,hBulk,hWt] with n hn hq hw
    exact ⟨hn,hq.1,hq.2,(hW n).le,hw⟩
  exact ⟨A,hA,B,hB,hAL,hAll⟩

set_option maxHeartbeats 10000000 in
theorem exists_tendsto_crossoverCompactFreeHeatLinearCubic_with_variance (k : ℕ) (hk : 0<k)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let G := ComplexUnitary (Fin k)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n : ProbabilityMeasure (Fin (L n)→G) :=
      ⟨Measure.pi (fun _ ↦ η n),by
        let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
        infer_instance⟩
    ∃ (ζ : G→M[k]) (εLog : ℝ) (σ : ℝ≥0),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (q₀=0 → (σ:ℝ)=crossoverCompactCriticalCubicVariance k) ∧
      Tendsto (fun n ↦ (ν n).map
        (fun x ↦ crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)))
        atTop (𝓝 ((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x))) := by
  intro G η ν
  classical
  let : Nonempty I[k] := ⟨⟨⟨0,hk⟩,⟨0,hk⟩⟩⟩
  let X := I[k]→ℝ
  let γ := Measure.pi (fun _ : I[k] ↦ gaussianReal 0 1)
  obtain ⟨A,hA,B,hB,hAL,hAll⟩ := exists_crossoverCompactCriticalStepBounds
    hδ q hBulk t ht L hL W hW hScale hRatio
  obtain ⟨ζ,C,εLog,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBound,hC₁,hC₂,_,hCubic⟩ :=
    exists_crossoverCompactFreeHeatGaussianCubicCoupling k hk hδ hδ' t q W ht hT L A B hA hB
      hAL hAll δLog s hLog hs
  let μ (n : ℕ) : ProbabilityMeasure (Fin (L n)→G×X) :=
    ⟨Measure.pi (fun _ ↦ C n),by
      have h : IsProbabilityMeasure ((C n).map Prod.fst) := hC₁ n ▸
        isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
      let : IsProbabilityMeasure (C n) :=
        (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp h
      infer_instance⟩
  let f (n : ℕ) (x : Fin (L n)→G×X) :=
    crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ Prod.fst ∘ x)
  let g (n : ℕ) (x : Fin (L n)→G×X) := crossoverCompactLinearCubicPhase (q n) (W n)
    (crossoverCompactGaussianStepLog (t n) ∘ Prod.snd ∘ x)
  let H (n : ℕ) (x : Fin (L n)→G×X) : Fin (L n)×I[k]→ℝ := fun p ↦ (x p.1).2 p.2
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp
      (measurable_pi_iff.mpr fun i ↦ (hζ.comp measurable_fst).comp (measurable_pi_apply i))
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp
      (measurable_pi_iff.mpr fun i ↦ ((continuous_crossoverCompactGaussianStepLog _).measurable.comp
        measurable_snd).comp (measurable_pi_apply i))
  have hH (n : ℕ) : MeasurePreserving (H n) (μ n : Measure _) (crossoverChannelGaussianProbability I[k] (L n)) := by
    let D : (Fin (L n)→G×X)→Fin (L n)→X := fun x i ↦ (x i).2
    have hD : MeasurePreserving D (μ n : Measure _) (Measure.pi fun _ : Fin (L n) ↦ γ) :=
      measurePreserving_pi _ _ (fun _ ↦ ⟨measurable_snd,hC₂ n⟩)
    let e := (Equiv.sigmaEquivProd (Fin (L n)) I[k]).symm
    have he := (measurePreserving_entryGroups e (gaussianReal 0 1)).symm (entryGroupsMeasurableEquiv e)
    exact he.comp hD
  let B₀ := crossoverCompactHermitianBasis k
  let Y (n : ℕ) := crossoverCompactWickScore (L:=L n) B₀ (crossoverScalarARWeight (q n) (L n)) (L n)
  let ρ n := crossoverChannelGaussianProbability I[k] (L n)
  let a n := Real.sqrt ((L n:ℝ)/W n)
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
  obtain ⟨σ,hGaussian,hSecond⟩ := exists_gaussianLimit_and_secondMoment_crossoverCompactWickScore
    B₀ hδ hδ' h₀ h₀' q hq hBulk L hL
  have hVariance (h : q₀=0) : (σ:ℝ)=crossoverCompactCriticalCubicVariance k := by
    have hq' : Tendsto q atTop (𝓝 0) := h ▸ hq
    exact tendsto_nhds_unique hSecond
      (tendsto_integral_sq_crossoverCompactWickScore_critical k hδ hδ' q hq' hBulk L hL)
  let Q := zeroMeanGaussianLaw σ
  have hGauss : Tendsto (fun n ↦ (ρ n).map (Y n)) atTop (𝓝 Q) := by
    have h := hGaussian.tendsto
    simp only [Measure.map_id] at h
    exact h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective rfl
  let T (r : ℝ×ℝ) := r.1*r.2
  have hT' : Continuous T := continuous_fst.mul continuous_snd
  have ha : Tendsto a atTop (𝓝 (Real.sqrt τ)) := hRatio.sqrt
  let P := Q.map (fun x : ℝ ↦ Real.sqrt τ*x)
  have hScaled : Tendsto (fun n ↦ (ρ n).map (fun x ↦ a n*Y n x)) atTop (𝓝 P) := by
    have h := (continuous_probabilityMeasure_map_of_joint_continuous hT').continuousAt.tendsto.comp
      (ha.prodMk_nhds hGauss)
    change Tendsto (fun n ↦ ((ρ n).map (Y n)).map _) atTop (𝓝 P) at h
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (measurable_const.mul measurable_id) (hY n)
  have hG : Tendsto (fun n ↦ (μ n).map (g n)) atTop (𝓝 P) := by
    refine hScaled.congr' ?_
    filter_upwards [hScale,hAll] with n hn hN
    let : NeZero (L n) := ⟨hN.1.ne'⟩
    have he : g n = (fun x ↦ a n*Y n x) ∘ H n := by
      funext x
      exact crossoverCompactLinearCubicPhase_gaussian_eq_wick (q n) (t n) (W n) hN.2.1
        (by linarith only [hN.2.2.1,hδ]) (ht n) (hW n) hn (H n x)
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [he,← Measure.map_map ((hY n).const_mul (a n)) (hH n).measurable,(hH n).map_eq]
  have hF := tendsto_probabilityMeasure_map_of_coupled_dist_zero μ f g hf hg (fun ε hε ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hCubic ε hε)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ measure_mono ?_)
    intro x hx
    change ε<dist (f n x) (g n x) at hx
    rw [Real.dist_eq] at hx
    exact hx.le) hG
  refine ⟨ζ,εLog,σ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hBound,hVariance,?_⟩
  refine hF.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let D : (Fin (L n)→G×X)→Fin (L n)→G := fun x i ↦ (x i).1
  let : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
  have hD : MeasurePreserving D (μ n : Measure _) (ν n : Measure _) :=
    measurePreserving_pi _ _ (fun _ ↦ ⟨measurable_fst,hC₁ n⟩)
  have he : f n=(fun x ↦ crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)) ∘ D := rfl
  simp only [ProbabilityMeasure.toMeasure_map]
  have hm : Measurable (fun x : Fin (L n)→G ↦
      crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp
      (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i))
  rw [he,← Measure.map_map hm hD.measurable,hD.map_eq]

theorem exists_tendsto_crossoverCompactFreeHeatLinearCubic (k : ℕ) (hk : 0<k)
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ (L n:ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let G := ComplexUnitary (Fin k)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n : ProbabilityMeasure (Fin (L n)→G) :=
      ⟨Measure.pi (fun _ ↦ η n),by
        let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
        infer_instance⟩
    ∃ (ζ : G→M[k]) (εLog : ℝ) (σ : ℝ≥0),
      0<εLog ∧ εLog≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<εLog → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,εLog≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      Tendsto (fun n ↦ (ν n).map
        (fun x ↦ crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)))
        atTop (𝓝 ((zeroMeanGaussianLaw σ).map (fun x : ℝ ↦ Real.sqrt τ*x))) := by
  intro G η ν
  obtain ⟨ζ,ε,σ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBound,_,hG⟩ :=
    exists_tendsto_crossoverCompactFreeHeatLinearCubic_with_variance k hk hδ hδ' h₀ h₀'
      q hq hBulk t ht hT L hL W hW hScale hRatio δLog s hLog hs
  exact ⟨ζ,ε,σ,hε,hεδ,hζ,hOdd,hHerm,hExp,hZero,hBound,hG⟩

end NHBandPoisson
