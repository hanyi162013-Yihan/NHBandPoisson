module

public import NHBandPoisson.CrossoverArcDensityJensen

/-! Apply window Jensen directly to an upper bound on the actual
marked simple-root sum around the circle. -/

@[expose] public noncomputable section

open Polynomial MeasureTheory Metric Set Real
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem lintegral_crossoverRingArcWindowFactorial_le_rootSumCircle
    {k l : ℕ} (A : Finset (Fin (l+1)))
    (hA : A.Nonempty) (a : Fin (l+1)→ℂ) {ε : ℂ} (hε : ε≠0)
    (b : ℂ→ℂ) (hb : Measurable b) {D : Set ℂ} (hD : IsCompact D)
    {δ P C : ℝ} (hδ : 0<δ) (hP : 0<P) (hC : 0<C)
    (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ)
    (hMass : crossoverRingArcWindowRootMeasure (W:=1+k) A a ε D univ=ENNReal.ofReal P)
    (hCircle : ∀ w∈sphere (0:ℂ) (2*δ),
      (∫⁻ X : BandMatrix (1+k) (l+1),
        (∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
          crossoverRingArcGaugedCompanionMark A a ε w b (D.indicator (fun _ ↦ 1)) (X,z))
        ∂matrixLaw (1+k) (l+1))≤ENNReal.ofReal C) :
    let N (X : BandMatrix (1+k) (l+1)) := crossoverArcWindowEquationCount A X a ε D
    (∫⁻ X,((N X*(N X-1):ℕ):ℝ≥0∞) ∂matrixLaw (1+k) (l+1))≤
      ENNReal.ofReal (P*(Real.log (C/P)/(2*Real.log 2))) := by
  intro N
  let Ω := BandMatrix (1+k) (l+1) × ℂ
  let ν := crossoverRingArcWindowRootMeasure (W:=1+k) A a ε D
  let p (x : Ω) := crossoverRingArcPencilPolynomial A x.1 a ε
  let count (x : Ω) := crossoverArcCompanionEquationCount A x.1 a ε x.2 δ
  let F (x : Ω × ℂ) := ‖Complex.exp (-x.2*conj (b x.1.2))*
    (crossoverArcPinnedCompanionPolynomial (p x.1) x.1.2).eval x.2‖^2
  have hM : Measurable count := measurable_crossoverArcCompanionEquationCount A a ε δ
  have hF : Measurable F := measurable_crossoverRingArcGaugedCompanion_sq A a ε b hb
  have hCont (x : Ω) : Continuous (fun w ↦ F (x,w)) := by
    have hE : Continuous (fun w : ℂ ↦ Complex.exp (-w*conj (b x.2))) :=
      Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    have hQ : Continuous (fun w : ℂ ↦ (crossoverArcPinnedCompanionPolynomial (p x) x.2).eval w) :=
      Polynomial.continuous _
    exact (hE.mul hQ).norm.pow 2
  have hPt : ∀ᵐ x ∂ν,Real.exp ((2*Real.log 2)*(count x:ℝ))≤circleAverage (fun w ↦ F (x,w)) 0 (2*δ) := by
    filter_upwards [ae_crossoverRingArcWindowRootMeasure_simpleRoot (W:=1+k) A a ε D] with x hx
    have hQ := eval_zero_crossoverArcPinnedCompanionPolynomial (p x) x.2 hx.2
    have hC' := crossover_exp_crossoverArcDiskRootCount_le
      (crossoverArcPinnedCompanionPolynomial (p x) x.2) (-conj (b x.2)) (hQ ▸ one_ne_zero) hδ
    have hI := crossoverArcCompanionEquationCount_le_diskRootCount A x.1 a ε x.2 δ hx.1 hx.2
    have hI' : (count x:ℝ)≤(crossoverArcDiskRootCount δ
        (crossoverArcPinnedCompanionPolynomial (p x) x.2):ℝ) := by
      dsimp only [count,p]
      exact_mod_cast hI
    have hlo : (2*Real.log 2:ℝ)≥0 := by positivity
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI' hlo)).trans ?_
    simpa [F,crossoverTiltedPolynomial,hQ,mul_comm,neg_mul,mul_neg] using hC'
  have hFi (w : ℂ) : Measurable (fun x : Ω ↦ ENNReal.ofReal (F (x,w))) :=
    (hF.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hCi (w : ℂ) (hw : w∈sphere (0:ℂ) (2*δ)) :
      (∫⁻ x,ENNReal.ofReal (F (x,w)) ∂ν)≤ENNReal.ofReal C := by
    let ψ : ℂ→ℝ≥0∞ := D.indicator (fun _ ↦ 1)
    have hEq (x : Ω) : (Prod.snd ⁻¹' D).indicator (fun x ↦ ENNReal.ofReal (F (x,w))) x=
        crossoverRingArcGaugedCompanionMark A a ε w b ψ x := by
      by_cases hx : x.2∈D <;> simp [F,p,ψ,crossoverRingArcGaugedCompanionMark,hx]
    rw [lintegral_crossoverRingArcWindowRootMeasure A a ε hD.measurableSet _ (hFi w)]
    refine (lintegral_congr (fun X : BandMatrix (1+k) (l+1) ↦ tsum_congr
      (fun z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε) ↦
        hEq (X,(z:ℂ))))).le.trans (hCircle w hw)
  have hVal := lintegral_natCount_le_log_circleMoment_finiteMeasure ν hP hMass hC
    (by positivity : 0<2*Real.log 2) (by positivity : 0<2*δ) count hM F hF hCont
    (fun _ _ ↦ sq_nonneg _) hPt hCi
  have hCount := lintegral_crossoverRingArcWindowFactorial_le_shiftPalm (by omega : 0<1+k)
    A hA a hε hD hDiam
  refine hCount.trans ?_
  refine le_trans ?_ hVal
  let G (x : Ω) := (Prod.snd ⁻¹' D).indicator (fun x ↦ (count x:ℝ≥0∞)) x
  have hG₀ : Measurable (fun x ↦ (count x:ℝ≥0∞)) :=
    (Measurable.of_discrete (f:=fun z : ℕ ↦ (z:ℝ≥0∞))).comp hM
  have hG : Measurable G := hG₀.indicator (measurable_snd hD.measurableSet)
  rw [lintegral_crossoverRingArcWindowRootMeasure A a ε hD.measurableSet _ hG₀]
  change _≤∫⁻ X,∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
    G (X,z) ∂matrixLaw (1+k) (l+1)
  rw [lintegral_crossoverRingArcRootSum_eq_shiftPalmMeasure (by omega : 0<1+k) A hA a hε G hG,
    ← lintegral_indicator hD.measurableSet]
  refine (lintegral_congr fun z ↦ ?_).le
  by_cases hz : z∈D <;> simp [G,count,hz]

end NHBandPoisson
