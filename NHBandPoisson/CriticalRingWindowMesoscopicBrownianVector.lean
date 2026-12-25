module

public import NHBandPoisson.CriticalRingWindowLogMassChordVector
public import NHBandPoisson.MultivariateGaussianDiagonalMap
public import NHBandPoisson.WeakConvergenceVaryingReadout

/-! At finitely many positive times in a growing arc, the physical
log-mass displacements have the Brownian covariance (3/2) min(s,t).
All coordinates use the common scale given by the length of that arc. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

def mesoscopicBrownianCovariance (t : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ (3/2)*min (t i) (t j)

omit [Fintype ι] [DecidableEq ι] in
theorem gaussianDiagonalCovariance_normalizedMesoscopic (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    gaussianDiagonalCovariance (Real.sqrt ∘ t) (normalizedMesoscopicCovariance t) =
      mesoscopicBrownianCovariance t := by
  ext i j
  unfold gaussianDiagonalCovariance normalizedMesoscopicCovariance mesoscopicBrownianCovariance
  simp only [Function.comp_apply]
  field_simp [(Real.sqrt_pos.mpr (ht i)).ne',(Real.sqrt_pos.mpr (ht j)).ne']

def ringPhysicalMesoscopicLogMassVector {L : ℕ} (W : ℝ) (b : ℕ)
    (i : Fin L) (j : ι → Fin L) (x : Fin L → ℝ) : E :=
  WithLp.toLp 2 (fun a ↦ (Real.sqrt W/Real.sqrt (b:ℝ))*(Real.log (x (i+j a))-Real.log (x i)))

omit [DecidableEq ι] in
theorem measurable_ringPhysicalMesoscopicLogMassVector {L : ℕ} (W : ℝ) (b : ℕ)
    (i : Fin L) (j : ι → Fin L) : Measurable (ringPhysicalMesoscopicLogMassVector W b i j) := by
  have h : Continuous (WithLp.toLp 2 : (ι → ℝ) → E) := PiLp.continuous_toLp 2 _
  exact h.measurable.comp (Measurable.of_eval fun a ↦
    ((Real.measurable_log.comp (measurable_pi_apply (i+j a))).sub
      (Real.measurable_log.comp (measurable_pi_apply i))).const_mul _)

omit [DecidableEq ι] in
theorem ringWindowPhysicalMesoscopicLogMassVector_eq_base
    (W L b : ℕ) [NeZero L] (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (i : Fin L) (j : ι → Fin L) :
    (ringWindowPhysicalBlockMassProbability W L left U).map (ringPhysicalMesoscopicLogMassVector (W:ℝ) b i j) =
      (ringWindowPhysicalBlockMassProbability W L left U).map (ringPhysicalMesoscopicLogMassVector (W:ℝ) b 0 j) := by
  let P := ringWindowPhysicalBlockMassProbability W L left U
  let T := cyclicBlockMassShift i
  let G := ringPhysicalMesoscopicLogMassVector (W:ℝ) b (0:Fin L) j
  let F := ringPhysicalMesoscopicLogMassVector (W:ℝ) b i j
  have hEq : G ∘ T = F := by
    funext x
    unfold F G T ringPhysicalMesoscopicLogMassVector cyclicBlockMassShift
    simp only [Function.comp_apply,zero_add,add_comm (j _) i]
  have hMap : (P : Measure (Fin L → ℝ)).map T = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowPhysicalBlockMassProbability_map_shift i left hU (W := W))
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure (Fin L → ℝ)).map F = (P : Measure (Fin L → ℝ)).map G
  rw [← hEq,← Measure.map_map (measurable_ringPhysicalMesoscopicLogMassVector _ _ _ _)
    (measurable_cyclicBlockMassShift i),hMap]

theorem ringPhysicalMesoscopicLogMassVector_eq_rescale {L b : ℕ} [NeZero L] (W : ℝ)
    (j : ι → Fin L) (hj : ∀ i, 0 < (j i).val) :
    ringPhysicalMesoscopicLogMassVector W b 0 j =
      gaussianDiagonalMap (fun i ↦ Real.sqrt (((j i).val:ℝ)/(b:ℝ))) ∘
        ringPhysicalScaledLogMassChordVector W j := by
  funext x
  ext i
  rw [Function.comp_apply,gaussianDiagonalMap_apply]
  change (Real.sqrt W/Real.sqrt (b:ℝ))*(Real.log (x (0+j i))-Real.log (x 0)) =
    Real.sqrt (((j i).val:ℝ)/(b:ℝ))*
      ((Real.sqrt W/Real.sqrt ((j i).val:ℝ))*(Real.log (x (0+j i))-Real.log (x 0)))
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  by_cases hB : Real.sqrt (b:ℝ) = 0
  · simp [hB]
  field_simp [hB,(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hj i))).ne']

set_option maxHeartbeats 10000000 in
theorem tendsto_ringWindowPhysicalMesoscopicLogMassVector_near_origin
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 ≤ A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (i : ∀ n, Fin (k n+1))
    (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) (hBlock : Tendsto b atTop atTop)
    (hRate : Tendsto (fun n ↦ (b n:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (j : ∀ n, ι → Fin (k n+1)) (hj : ∀ n a, 0 < (j n a).val) (hShort : ∀ n a, (j n a).val ≤ b n)
    (t : ι → ℝ) (ht : ∀ a, 0 < t a)
    (hTime : ∀ a, Tendsto (fun n ↦ ((j n a).val:ℝ)/(b n:ℝ)) atTop (𝓝 (t a))) :
    (mesoscopicBrownianCovariance t).PosSemidef ∧
    Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) (left n) (U n)).map
      (ringPhysicalMesoscopicLogMassVector ((m n+2:ℕ):ℝ) (b n) (i n) (j n))) atTop
        (𝓝 (centeredMultivariateGaussianProbability (mesoscopicBrownianCovariance t))) := by
  obtain ⟨hS,h⟩ := tendsto_ringWindowPhysicalScaledLogMassChordVector_near_origin
    m k hk hWidth hA₀ hA hLower hUpper r hr hRadius U hU hSub hCount left b hb hBlock hRate
    j hj hShort t ht hTime
  have hEq := gaussianDiagonalCovariance_normalizedMesoscopic t ht
  refine ⟨hEq ▸ gaussianDiagonalCovariance_posSemidef (Real.sqrt ∘ t) hS,?_⟩
  let d (n : ℕ) (a : ι) := Real.sqrt (((j n a).val:ℝ)/(b n:ℝ))
  let F (n : ℕ) := gaussianDiagonalMap (d n)
  let G := gaussianDiagonalMap (Real.sqrt ∘ t)
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) {x : ℕ → E} {y : E}
      (hx : Tendsto x atTop (𝓝 y)) :
      Tendsto (fun n ↦ F (ψ n) (x n)) atTop (𝓝 (G y)) := by
    let V (n : ℕ) (a : ι) := F (ψ n) (x n) a
    let Y (a : ι) := G y a
    have hV : Tendsto V atTop (𝓝 Y) := by
      apply tendsto_pi_nhds.mpr
      intro a
      change Tendsto (fun n ↦ gaussianDiagonalMap (d (ψ n)) (x n) a) atTop
        (𝓝 (gaussianDiagonalMap (Real.sqrt ∘ t) y a))
      simp only [gaussianDiagonalMap_apply,Function.comp_apply]
      exact ((Real.continuous_sqrt.tendsto (t a)).comp ((hTime a).comp hψ)).mul
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) a).continuousAt.tendsto.comp hx)
    exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto Y).comp hV
  have hT := tendsto_probabilityMeasure_map_of_varying_readout h (fun n ↦ F n)
    (fun n ↦ (F n).continuous.measurable) G G.continuous hSeq
  rw [show (centeredMultivariateGaussianProbability (normalizedMesoscopicCovariance t)).map G = _ from
    map_centeredMultivariateGaussianProbability_diagonal (Real.sqrt ∘ t) hS,hEq] at hT
  refine hT.congr fun n ↦ ?_
  rw [ringWindowPhysicalMesoscopicLogMassVector_eq_base _ _ _ _ (hU n),
    ringPhysicalMesoscopicLogMassVector_eq_rescale _ _ (hj n)]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (F n).continuous.measurable (measurable_ringPhysicalScaledLogMassChordVector _ _)]

end NHBandPoisson
