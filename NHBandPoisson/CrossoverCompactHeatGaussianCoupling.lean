module

public import NHBandPoisson.CrossoverCompactHeatChartOverlapRate
public import NHBandPoisson.MeasureSubcouplingExtension

/-! The common part of the heat chart and Gaussian laws gives a
coupling whose actual group step is the Gaussian exponential with
probability tending to one. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 6500000 in
theorem exists_crossoverCompactHeatStep_gaussianCoupling (k : ℕ) :
    ∀ (t : ℕ→ℝ), (∀ n,0<t n) → Tendsto t atTop (𝓝 0) →
    let E n := @ginibreHermitianCoordinateExp k ∘ crossoverCompactHeatCoordinates (t n)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    ∃ (C : ℕ→Measure (ComplexUnitary (Fin k)×(Fin k×Fin k→ℝ))) (K : ℝ), 0<K ∧
      (∀ n,(C n).map Prod.fst=η n) ∧ (∀ n,(C n).map Prod.snd=γ) ∧
      (∀ᶠ n in atTop, C n {p | p.1≠E n p.2}≤ENNReal.ofReal (K*t n)) ∧
      Tendsto (fun n ↦ C n {p | p.1≠E n p.2}) atTop (𝓝 0) := by
  intro t ht hLim E η γ
  let X := Fin k×Fin k→ℝ
  let G := ComplexUnitary (Fin k)
  obtain ⟨ε₁,hε₁,hChart⟩ := exists_lintegral_crossoverCompactHeatStep_eq_gaussian_chart k
  obtain ⟨ε₂,hε₂,hOverlap⟩ := exists_crossoverCompactHeatGaussianChart_overlap_rate k
  let ε := min ε₁ ε₂
  obtain ⟨T,K,hT,hK,hRate⟩ := hOverlap ε ⟨lt_min hε₁ hε₂,min_le_right _ _⟩
  let A n := {x : X | t n*(∑ p,x p^2)<ε}
  let R n := crossoverCompactHeatGaussianChart (k:=k) (t n) ε
  let F (n : ℕ) (x : X) := min (ENNReal.ofReal (R n x)) 1
  let M n := γ.withDensity (F n)
  let P (n : ℕ) (x : X) : G×X := (E n x,x)
  let S n := (M n).map (P n)
  have hE (n : ℕ) : Continuous (E n) :=
    continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates (t n))
  have hP (n : ℕ) : Measurable (P n) := (hE n).measurable.prodMk measurable_id
  have hR (n : ℕ) : Measurable (R n) := measurable_crossoverCompactHeatGaussianChart _ _
  have hF (n : ℕ) : Measurable (F n) := (hR n).ennreal_ofReal.min measurable_const
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have h : Continuous (fun x : X ↦ t n*(∑ p,x p^2)) := by fun_prop
    exact measurableSet_lt h.measurable measurable_const
  have hS₁ (n : ℕ) : (S n).map Prod.fst≤η n := by
    obtain ⟨hIm,_,hStep⟩ := hChart ε (min_le_left _ _) (t n) (ht n)
    have hIdent : (γ.withDensity (fun x ↦ ENNReal.ofReal (R n x))).map (E n) =
        (η n).restrict (E n '' A n) := by
      apply Measure.ext
      intro B hB
      let f := B.indicator (fun _ : G ↦ (1:ℝ≥0∞))
      have hf : Measurable f := measurable_const.indicator hB
      have h := hStep f hf
      have hLeft : (∫⁻ u in E n '' A n,f u ∂η n) = ((η n).restrict (E n '' A n)) B := by
        dsimp only [f]
        rw [lintegral_indicator hB,lintegral_const,one_mul,Measure.restrict_apply_univ]
      rw [Measure.map_apply (hE n).measurable hB,withDensity_apply _ ((hE n).measurable hB),
        ← lintegral_indicator ((hE n).measurable hB),← hLeft,h,← lintegral_indicator (hA n)]
      apply lintegral_congr
      intro x
      change (E n ⁻¹' B).indicator (fun y ↦ ENNReal.ofReal (R n y)) x =
        (A n).indicator (fun y ↦ ENNReal.ofReal (crossoverCompactHeatGaussianDensity (t n) y)*f (E n y)) x
      by_cases hx : x∈A n
      · have hr : R n x=crossoverCompactHeatGaussianDensity (t n) x :=
          ite_eq_left (show t n*(∑ p,x p^2)<ε from hx)
        rw [indicator_of_mem hx]
        by_cases hb : E n x∈B
        · simp only [f,indicator_of_mem (show x∈E n ⁻¹' B from hb),indicator_of_mem hb,hr,mul_one]
        · simp only [f,indicator_of_notMem (show x∉E n ⁻¹' B from hb),indicator_of_notMem hb,mul_zero]
      · have hr : R n x=0 := ite_eq_right (show ¬t n*(∑ p,x p^2)<ε from hx)
        rw [indicator_of_notMem hx]
        by_cases hb : x∈E n ⁻¹' B
        · rw [indicator_of_mem hb,hr,ENNReal.ofReal_zero]
        · rw [indicator_of_notMem hb]
    change ((M n).map (P n)).map Prod.fst≤_
    rw [Measure.map_map measurable_fst (hP n)]
    change (M n).map (E n)≤_
    refine (Measure.map_mono (withDensity_mono (ae_of_all _ (fun _ ↦ min_le_left ..)))
      (hE n).measurable).trans ?_
    rw [hIdent]
    exact Measure.restrict_le_self
  have hS₂ (n : ℕ) : (S n).map Prod.snd≤γ := by
    change ((M n).map (P n)).map Prod.snd≤γ
    rw [Measure.map_map measurable_snd (hP n)]
    change (M n).map id≤γ
    rw [Measure.map_id]
    exact (withDensity_mono (ae_of_all γ fun x ↦ (min_le_right
      (ENNReal.ofReal (R n x)) (1:ℝ≥0∞)))).trans_eq withDensity_one
  have hMass (n : ℕ) : S n univ=(∫⁻ x,F n x ∂γ) := by
    rw [show S n=(M n).map (P n) from rfl,Measure.map_apply (hP n) MeasurableSet.univ,
      Set.preimage_univ]
    exact withDensity_apply _ MeasurableSet.univ |>.trans (by rw [Measure.restrict_univ])
  have hAgree (n : ℕ) : S n {p | p.1≠E n p.2}=0 := by
    have hMeas : MeasurableSet {p : G×X | p.1≠E n p.2} :=
      (measurableSet_eq_fun measurable_fst ((hE n).measurable.comp measurable_snd)).compl
    rw [show S n=(M n).map (P n) from rfl,Measure.map_apply (hP n) hMeas]
    have he : (P n) ⁻¹' {p : G×X | p.1≠E n p.2}=∅ := by ext x; simp [P]
    rw [he,measure_empty]
  have hChoose (n : ℕ) :
      ∃ C : Measure (G×X), C.map Prod.fst=η n ∧ C.map Prod.snd=γ ∧
        C {p | p.1≠E n p.2}≤1-S n univ := by
    let : IsProbabilityMeasure (η n) := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
    obtain ⟨C,h₁,h₂,_,H⟩ := exists_measureCoupling_extending_submeasure (η n) γ (S n) (hS₁ n) (hS₂ n)
    exact ⟨C,h₁,h₂,H _ (measurableSet_eq_fun measurable_fst
      ((hE n).measurable.comp measurable_snd)).compl (hAgree n)⟩
  choose C h₁ h₂ hC using hChoose
  have hErr : ∀ᶠ n in atTop,C n {p | p.1≠E n p.2}≤ENNReal.ofReal (K*t n) := by
    filter_upwards [hLim.eventually_lt_const hT] with n hn
    have h := hRate (t n) (ht n) hn.le
    exact (hC n).trans (hMass n ▸ h)
  refine ⟨C,K,hK,h₁,h₂,hErr,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) hErr⟩
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLim.const_mul K)
  simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using h

end NHBandPoisson
