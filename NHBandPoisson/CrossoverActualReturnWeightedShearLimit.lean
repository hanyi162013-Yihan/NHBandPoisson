module

public import NHBandPoisson.CrossoverFrozenReturnPushforward
public import NHBandPoisson.CrossoverPositiveReturnNormalization

/-! The exact finite return weight can be included in the weak limit
of a conditioned shear row when its second moments are bounded. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "S[" k "]" => C(unitInterval,R[k])
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "H[" k "]" => (I[k]→C(unitInterval,ℝ))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

private theorem measurable_crossoverConditionedPathAndReturn
    {k : ℕ} (C : X[k]→S[k]) (hC : Measurable C) (A : R[k]) :
    Measurable (fun p : X[k]×V[k] ↦
      ((p.1,crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C p.1)) p.2),
        crossoverGaussianReturnDensityRatio A (C p.1 1))) := by
  have hR : Measurable (fun B : S[k] ↦ crossoverGaussianReturnDensityRatio A (B 1)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div
      ((continuous_eval_const (1:unitInterval)).matrix_det.measurable))
  have hT : Measurable (fun p : X[k]×V[k] ↦
      crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C p.1)) p.2) :=
    continuous_crossoverMatrixTerminalRegressionPath.measurable.comp
      ((measurable_crossoverMatrixTerminalCoefficient.comp (hC.comp measurable_fst)).prodMk measurable_snd)
  exact (measurable_fst.prodMk hT).prodMk (hR.comp (hC.comp measurable_fst))

attribute [local irreducible] crossoverMatrixRowEndpointCrossMoment crossoverCyclicComplexShearFiberLaw
  crossoverGaussianBlockPrefixPath ginibreTangentFrozenClosingWeight

set_option maxHeartbeats 6300000 in
theorem exists_tendsto_crossoverActualShear_returnNormalizedTest
    (k : ℕ) (hk : 0<k) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (μ : (n : ℕ)→ProbabilityMeasure F[k,l n])
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let w := crossoverPositiveShearPathWeight k
    let t := 3*(τ/2)/(2*(1-q₀))
    let β := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let C (n : ℕ) (x : X[k]) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun s ↦ w (x,s)))
    let T (n : ℕ) (p : F[k,l n]×D[k,l n]) :=
      (crossoverPositiveShearFrozenPaths k (l n) p.1,crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight p.1 i)ᴴ) p.2)
    let B (n : ℕ) (p : F[k,l n]×D[k,l n]) :=
      let x := T n p
      (x.1,crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C n x.1)) x.2)
    let R (n : ℕ) (f : F[k,l n]) := ginibreRowConstraintDensityRatio
      (ginibreCyclicComplexRowCovariance (l n) (q n) (W n)) (ginibreTangentFrozenClosingWeight f)
    let J (n : ℕ) := (μ n).prod (ν n)
    (∃ M : ℝ,∀ᶠ n in atTop,Integrable (fun p ↦ (R n p)^2) (μ n:Measure F[k,l n]) ∧
      (∫ p,(R n p)^2 ∂(μ n:Measure F[k,l n]))≤M) →
    ∀ {μ₀ : ProbabilityMeasure X[k]},
      Tendsto (fun n ↦ (μ n).map (crossoverPositiveShearFrozenPaths k (l n))) atTop (𝓝 μ₀) →
      ∃ (G : X[k]×H[k]→X[k]×V[k]) (P₀ : X[k]→ProbabilityMeasure V[k]),
        Measurable G ∧ Continuous P₀ ∧
        let C₀ (x : X[k]) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
        let Q := (μ₀.prod β).map G
        let B₀ (x : X[k]×V[k]) :=
          (x.1,crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C₀ x.1)) x.2)
        let R₀ (x : X[k]) := crossoverGaussianReturnDensityRatio (t • (1:R[k])) (C₀ x 1)
        ∀ f : BoundedContinuousFunction (X[k]×V[k]) ℂ,
          Tendsto (fun n ↦
            (∫ p,(R n p.1:ℂ)*f (B n p) ∂(J n:Measure (F[k,l n]×D[k,l n])))/
            (∫ p,(R n p.1:ℂ) ∂(J n:Measure (F[k,l n]×D[k,l n])))) atTop
            (𝓝 ((∫ x,(R₀ x.1:ℂ)*f (B₀ x) ∂(Q:Measure (X[k]×V[k])))/
              (∫ x,(R₀ x.1:ℂ) ∂(Q:Measure (X[k]×V[k]))))) := by
  intro ν w t β C T B R J hMoments μ₀ hμ
  obtain ⟨G,P₀,hG,hP₀,hC,hC₀,hEnd,hJoint⟩ :=
    exists_tendsto_crossoverActualFrozenShearConditionedLaw_with_covariance k hk l hL μ hμ q
      hq₀ hq₀' hδ hδ' hq hBulk hQL W hW hτ hRatio
  refine ⟨G,P₀,hG,hP₀,?_⟩
  intro C₀ Q B₀ R₀ f
  let Y := X[k]×V[k]
  let e (p : X[k]×(V[k]×ℝ)) : Y×ℝ := ((p.1,p.2.1),p.2.2)
  have he : Continuous e := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  let A (n : ℕ) := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
  let L (n : ℕ) (p : Y) :=
    ((p.1,crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient (C n p.1)) p.2),
      crossoverGaussianReturnDensityRatio (A n) (C n p.1 1))
  let L₀ (p : Y) := (B₀ p,R₀ p.1)
  have hLₙ (n : ℕ) : Measurable (L n) := measurable_crossoverConditionedPathAndReturn (C n) (hC n) (A n)
  have hL₀ : Measurable L₀ := measurable_crossoverConditionedPathAndReturn C₀ hC₀.measurable (t • (1:R[k]))
  have hT (n : ℕ) : Measurable (T n) := by
    have hWgt : Measurable (fun p : F[k,l n]×D[k,l n] ↦ fun i : Fin (l n+1) ↦
        gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight p.1 i)ᴴ) := by
      refine measurable_pi_iff.mpr fun i ↦ continuous_gaussianComplexMatrixRealification.measurable.comp ?_
      exact continuous_id.matrix_conjTranspose.measurable.comp ((measurable_pi_apply i).comp
        (measurable_ginibreTangentFrozenClosingWeight.comp measurable_fst))
    have hWgtCont : Measurable (fun p : (Fin (l n+1)→I[k]→I[k]→ℝ)×D[k,l n] ↦
        crossoverGaussianBlockPrefixPath (fun i a b ↦ p.1 i a b) p.2) := by
      apply Continuous.measurable
      exact continuous_crossoverGaussianBlockPrefixPath_joint
    have hWgtPi : Measurable (fun p : F[k,l n]×D[k,l n] ↦ fun i a b ↦
        gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight p.1 i)ᴴ a b) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
      exact ((measurable_pi_apply b).comp (measurable_pi_apply a)).comp ((measurable_pi_apply i).comp hWgt)
    exact ((measurable_crossoverPositiveShearFrozenPaths k (l n)).comp measurable_fst).prodMk
      (hWgtCont.comp (hWgtPi.prodMk measurable_snd))
  let T₁ (n : ℕ) (p : F[k,l n]×D[k,l n]) := (B n p,R n p.1)
  have hT₁ (n : ℕ) : T₁ n=L n ∘ T n := by
    funext p
    refine Prod.ext rfl ?_
    exact ginibreActualFrozenShear_returnRatio_eq_path p.1 (hq n) hδ hδ' (hBulk n) (hW n)
  have hT₁m (n : ℕ) : Measurable (T₁ n) := by
    rw [hT₁ n]
    exact (hLₙ n).comp (hT n)
  let P (n : ℕ) := (J n).map (T₁ n)
  let Q₁ := Q.map L₀
  let Sₙ (n : ℕ) (p : Y) : X[k]×(V[k]×ℝ) := ((L n p).1.1,(L n p).1.2,(L n p).2)
  let S₀ (p : Y) : X[k]×(V[k]×ℝ) := ((L₀ p).1.1,(L₀ p).1.2,(L₀ p).2)
  have hSₙ (n : ℕ) : Measurable (Sₙ n) := (hLₙ n).fst.fst.prodMk ((hLₙ n).fst.snd.prodMk (hLₙ n).snd)
  have hS₀ : Measurable S₀ := hL₀.fst.fst.prodMk (hL₀.fst.snd.prodMk hL₀.snd)
  have hQEq : (Q.map S₀).map e=Q₁ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map he.measurable hS₀]
    rfl
  have hPEq (n : ℕ) : ((((J n).map (T n)).map (Sₙ n)).map e)=P n := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map he.measurable (hSₙ n)]
    change (Measure.map (L n) (Measure.map (T n) (J n:Measure _)))=Measure.map (T₁ n) (J n:Measure _)
    rw [Measure.map_map (hLₙ n) (hT n),← hT₁ n]
  have hP : Tendsto P atTop (𝓝 Q₁) := by
    have h' : Tendsto (fun n ↦ ((J n).map (T n)).map (Sₙ n)) atTop (𝓝 (Q.map S₀)) := hJoint
    have h := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp h'
    change Tendsto (fun n ↦ ((((J n).map (T n)).map (Sₙ n)).map e)) atTop (𝓝 ((Q.map S₀).map e)) at h
    rw [hQEq] at h
    exact h.congr hPEq
  obtain ⟨M,HM⟩ := hMoments
  have hSquare : ∀ᶠ n in atTop,Integrable (fun x : Y×ℝ ↦ x.2^2) (P n:Measure (Y×ℝ)) ∧
      (∫ x : Y×ℝ,x.2^2 ∂(P n:Measure (Y×ℝ)))≤M := by
    filter_upwards [HM] with n hn
    obtain ⟨hI,hEq⟩ := integrable_and_integral_square_crossoverFrozenReturn_pushforward
      (μ n) (ν n) (q n) (W n) (B n) (hT₁m n).fst
    exact ⟨hI.mpr hn.1,hEq.trans_le hn.2⟩
  have hPos : ∀ᵐ p : Y×ℝ ∂(Q₁:Measure (Y×ℝ)),0<p.2 := by
    have ht : 0<t := by unfold t; positivity
    have hA : (t • (1:R[k])).PosDef := Matrix.PosDef.one.smul ht
    change ∀ᵐ p : Y×ℝ ∂(Q:Measure Y).map L₀,p∈{p : Y×ℝ | 0<p.2}
    refine (ae_map_iff hL₀.aemeasurable (measurableSet_lt measurable_const measurable_snd)).mpr ?_
    exact ae_of_all _ fun p ↦ Real.sqrt_pos.mpr (div_pos hA.det_pos (hEnd p.1).det_pos)
  have hWeighted := tendsto_crossoverReturnNormalizedTest_of_pos hP hSquare hPos f
  have hF : Measurable (fun p : Y×ℝ ↦ (p.2:ℂ)*f p.1) :=
    (Complex.measurable_ofReal.comp measurable_snd).mul (f.continuous.measurable.comp measurable_fst)
  have hID : Measurable (fun p : Y×ℝ ↦ (p.2:ℂ)) := Complex.measurable_ofReal.comp measurable_snd
  have hE (n : ℕ) : (∫ p,(p.2:ℂ)*f p.1 ∂(P n:Measure (Y×ℝ)))=
      ∫ p,(R n p.1:ℂ)*f (B n p) ∂(J n:Measure (F[k,l n]×D[k,l n])) :=
    integral_map (hT₁m n).aemeasurable hF.aestronglyMeasurable
  have hD (n : ℕ) : (∫ p,(p.2:ℂ) ∂(P n:Measure (Y×ℝ)))=
      ∫ p,(R n p.1:ℂ) ∂(J n:Measure (F[k,l n]×D[k,l n])) :=
    integral_map (hT₁m n).aemeasurable hID.aestronglyMeasurable
  have hE₀ : (∫ p,(p.2:ℂ)*f p.1 ∂(Q₁:Measure (Y×ℝ)))=
      ∫ p,(R₀ p.1:ℂ)*f (B₀ p) ∂(Q:Measure Y) :=
    integral_map hL₀.aemeasurable hF.aestronglyMeasurable
  have hD₀ : (∫ p,(p.2:ℂ) ∂(Q₁:Measure (Y×ℝ)))=∫ p,(R₀ p.1:ℂ) ∂(Q:Measure Y) :=
    integral_map hL₀.aemeasurable hID.aestronglyMeasurable
  simpa only [hE,hD,hE₀,hD₀] using hWeighted

end NHBandPoisson
