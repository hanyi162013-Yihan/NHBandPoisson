module

public import NHBandPoisson.IndependentEigenlineProjectorFactorization
public import NHBandPoisson.CircularGaussianProductComponentLaw
public import NHBandPoisson.UnitExponentialThresholdBernoulli

/-! One strict threshold per selected line has an explicit independent
Bernoulli law under the independent normalized projector limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem map_gaussianSingleLineProjectorLaw_offDiagonalPart (rs : ℕ × ℕ)
    (hrs : rs.1 ≠ rs.2) (imag : Bool) :
    gaussianSingleLineProjectorLaw.map (fun v ↦ complexPart imag (v rs)) =
      ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) := by
  let κ := Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))
  let η := circularGaussian (1 / 2)
  let F (p : ℂ × ℂ) := complexPart imag (p.2 * conj p.1)
  let R (z : ℕ → ℂ) (p : ℕ × ℕ) := z p.1 * conj (z p.2)
  let E (z : ℕ → ℂ) := (z rs.2, z rs.1)
  have hF : Measurable F := (continuous_complexPart imag).measurable.comp
    (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
  have hE : Measurable E := (measurable_pi_apply rs.2).prodMk (measurable_pi_apply rs.1)
  let T (v : ℕ × ℕ → ℂ) := complexPart imag (v rs)
  have hT : Measurable T := (continuous_complexPart imag).measurable.comp (measurable_pi_apply rs)
  have hR : Measurable R := measurable_gaussianSingleLineProjectorReadout
  change (κ.map R).map T = _
  rw [Measure.map_map hT hR]
  change κ.map (F ∘ E) = _
  rw [← Measure.map_map hF hE, show κ.map E = η.prod η from Measure.infinitePi_map_eval_prod hrs.symm]
  exact map_circularGaussian_prod_mul_conj_complexPart imag

theorem map_gaussianSingleLineProjectorLaw_diagonalReal (r : ℕ) :
    gaussianSingleLineProjectorLaw.map (fun v ↦ (v (r, r)).re) = expMeasure 1 := by
  let κ := Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))
  let R (z : ℕ → ℂ) (p : ℕ × ℕ) := z p.1 * conj (z p.2)
  let T (v : ℕ × ℕ → ℂ) := (v (r, r)).re
  have hT : Measurable T := Complex.continuous_re.measurable.comp (measurable_pi_apply (r, r))
  have hR : Measurable R := measurable_gaussianSingleLineProjectorReadout
  change (κ.map R).map T = _
  rw [Measure.map_map hT hR]
  have hEq : T ∘ R =
      (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (fun z : ℕ → ℂ ↦ z r) := by
    funext z
    change (z r * conj (z r)).re = ‖z r‖ ^ 2
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hN : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
  rw [hEq, ← Measure.map_map hN (measurable_pi_apply r)]
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2)) r).map_eq]
  simpa using circularGaussian_map_norm_sq (σ := 1 / 2) (by norm_num)

def singleLineProjectorThresholdParameter (rs : ℕ × ℕ) (imag : Bool) (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨gaussianSingleLineProjectorLaw.real {v | t < complexPart imag (v rs)},
    measureReal_nonneg, measureReal_le_one⟩

theorem singleLineProjectorThresholdParameter_offDiagonal
    (rs : ℕ × ℕ) (hrs : rs.1 ≠ rs.2) (imag : Bool) (t : ℝ) :
    (singleLineProjectorThresholdParameter rs imag t : ℝ) =
      if 0 ≤ t then Real.exp (-(2 * t)) / 2 else 1 - Real.exp (2 * t) / 2 := by
  let F (v : ℕ × ℕ → ℂ) := complexPart imag (v rs)
  have hF : Measurable F := (continuous_complexPart imag).measurable.comp (measurable_pi_apply rs)
  have hD : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) :=
    (measurable_fst.sub measurable_snd).div_const 2
  change gaussianSingleLineProjectorLaw.real (F ⁻¹' Ioi t) = _
  rw [← map_measureReal_apply hF measurableSet_Ioi, map_gaussianSingleLineProjectorLaw_offDiagonalPart rs hrs,
    map_measureReal_apply hD measurableSet_Ioi]
  exact real_unitExpProd_halfDifference_tail t

theorem singleLineProjectorThresholdParameter_diagonalReal (r : ℕ) (t : ℝ) :
    (singleLineProjectorThresholdParameter (r, r) false t : ℝ) = Real.exp (-max t 0) := by
  let F (v : ℕ × ℕ → ℂ) := (v (r, r)).re
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_pi_apply (r, r))
  change gaussianSingleLineProjectorLaw.real (F ⁻¹' Ioi t) = _
  rw [← map_measureReal_apply hF measurableSet_Ioi, map_gaussianSingleLineProjectorLaw_diagonalReal]
  exact real_unitExp_Ioi_eq_thresholdParameter t

theorem map_gaussianSingleLineProjectorLaw_threshold (rs : ℕ × ℕ) (imag : Bool) (t : ℝ) :
    gaussianSingleLineProjectorLaw.map (fun v ↦ decide (t < complexPart imag (v rs))) =
      bernoulliMeasure true false (singleLineProjectorThresholdParameter rs imag t) := by
  let T (v : ℕ × ℕ → ℂ) := decide (t < complexPart imag (v rs))
  let B := {v : ℕ × ℕ → ℂ | t < complexPart imag (v rs)}
  have hF : Measurable (fun v : ℕ × ℕ → ℂ ↦ complexPart imag (v rs)) :=
    (continuous_complexPart imag).measurable.comp (measurable_pi_apply rs)
  have hB : MeasurableSet B := measurableSet_lt measurable_const hF
  have hT : Measurable T := (measurable_unitExponentialThreshold t).comp hF
  have hTrue : T ⁻¹' {true} = B := by ext v; simp [T, B]
  have hFalse : T ⁻¹' {false} = Bᶜ := by ext v; simp [T, B]
  let : IsProbabilityMeasure (gaussianSingleLineProjectorLaw.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  change gaussianSingleLineProjectorLaw.map T = _
  apply ext_iff_measureReal_singleton.mpr
  intro b
  cases b
  · rw [map_measureReal_apply hT (measurableSet_singleton false), hFalse, measureReal_compl hB]
    simp [bernoulliMeasure_real_apply _ (measurableSet_singleton false),
      singleLineProjectorThresholdParameter, B]
  · rw [map_measureReal_apply hT (measurableSet_singleton true), hTrue]
    simp [bernoulliMeasure_real_apply _ (measurableSet_singleton true),
      singleLineProjectorThresholdParameter, B]

set_option maxHeartbeats 7500000 in
theorem map_independentEigenlineProjectorThresholdLabel_eq_product
    {X K I : Type*} [MeasurableSpace X] [MeasurableSpace K] [Fintype I] [DecidableEq I]
    (Q : ProbabilityMeasure X) {c : X → K} (hc : Measurable c) {k : ℕ}
    (rs : Fin k → ℕ × ℕ) (line : Fin k → I) (hLine : Injective line) (imag : Fin k → Bool) (t : Fin k → ℝ) :
    (independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q : Measure (X × (ℕ × ℕ → I → ℂ))).map
        (eigenlineProjectorThresholdLabel c rs line imag t) =
      ((Q : Measure X).map c).prod
        (Measure.pi (fun j ↦ bernoulliMeasure true false (singleLineProjectorThresholdParameter (rs j) (imag j) (t j)))) := by
  let T (j : Fin k) (v : ℕ × ℕ → ℂ) := decide (t j < complexPart (imag j) (v (rs j)))
  have hT (j : Fin k) : Measurable (T j) :=
    (measurable_unitExponentialThreshold (t j)).comp
      ((continuous_complexPart (imag j)).measurable.comp (measurable_pi_apply (rs j)))
  have h := map_independentEigenlineProjectorRowsWithGeometryLaw_lineReadouts Q hc line hLine hT
  change _ = ((Q : Measure X).map c).prod (Measure.pi (fun j ↦ gaussianSingleLineProjectorLaw.map (T j))) at h
  rw [show (fun j ↦ gaussianSingleLineProjectorLaw.map (T j)) =
    (fun j ↦ bernoulliMeasure true false (singleLineProjectorThresholdParameter (rs j) (imag j) (t j))) from
      funext fun j ↦ map_gaussianSingleLineProjectorLaw_threshold (rs j) (imag j) (t j)] at h
  exact h

end NHBandPoisson
