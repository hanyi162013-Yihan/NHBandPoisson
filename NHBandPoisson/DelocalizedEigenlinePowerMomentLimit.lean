module

public import NHBandPoisson.FlatEigenlinePowerMomentLimit
public import NHBandPoisson.DelocalizedSampledBlockFlatness

/-! Theorem 1.1 implies a universal, independent vector Gaussian
fluctuation for sampled bulk eigenlines under polynomially likely
conditioning, after exact profile-dependent centering and scaling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

universe u v

theorem tendsto_widthMinusOne_of_delocalizedBlockScale (W L : ℕ → ℕ)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((W n : ℝ) + 1) ^ 2 /
      (((((W n + 1) * L n) : ℕ) : ℝ) * Real.log (((((W n + 1) * L n) : ℕ) : ℝ)))) atTop atTop) :
    Tendsto W atTop atTop := by
  let N n := (((((W n + 1) * L n) : ℕ) : ℝ))
  have hNr : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hLog := Real.tendsto_log_atTop.comp hNr
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hLog.eventually_ge_atTop 1, hScale.eventually_ge_atTop 1, hN.eventually_ge_atTop ((k + 1) * (k + 1))]
    with n hLn hSn hNn
  change 1 ≤ Real.log (N n) at hLn
  have hNP : 0 < N n := by
    dsimp [N]
    exact_mod_cast (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)).trans_le hNn
  have hD : 0 < N n * Real.log (N n) := mul_pos hNP (zero_lt_one.trans_le hLn)
  have hSq : N n ≤ ((W n : ℝ) + 1) ^ 2 :=
    (le_mul_of_one_le_right hNP.le hLn).trans
      (by simpa only [one_mul] using (le_div_iff₀ hD).mp hSn)
  have hSqNat : (W n + 1) * L n ≤ (W n + 1) * (W n + 1) := by
    exact_mod_cast (show (((W n + 1) * L n : ℕ) : ℝ) ≤
      (((W n + 1 : ℕ) : ℝ) * ((W n + 1 : ℕ) : ℝ)) by
        simpa only [N, Nat.cast_add, Nat.cast_one, pow_two] using hSq)
  exact Nat.succ_le_succ_iff.mp (Nat.mul_self_le_mul_self_iff.mp (hNn.trans hSqNat))

theorem theorem1_1_conditionedSampledSitePowerMomentLimit {I : Type u} [Fintype I] [DecidableEq I] (p : I → ℕ)
    {X : Type v} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (W L : ℕ → ℕ) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hScale : Tendsto (fun n ↦ ((W n : ℝ) + 1) ^ 2 /
      (((((W n + 1) * L n) : ℕ) : ℝ) * Real.log (((((W n + 1) * L n) : ℕ) : ℝ)))) atTop atTop)
    (E : ∀ n, Set (ℂ × (Fin (L n) → ℝ))) (hE : ∀ n, MeasurableSet (E n))
    (hBulk : ∀ n, E n ⊆ Prod.fst ⁻¹' bulk δ)
    (hPos : ∀ n, rightEigenpairIntensity (W n + 1) (L n) (spectralAndBlockMasses ⁻¹' E n) ≠ 0)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hFloor : ∀ᶠ n in atTop, c * (((((W n + 1) * L n) : ℕ) : ℝ)) ^ (-A) ≤
      (rightEigenpairIntensity (W n + 1) (L n)).real (spectralAndBlockMasses ⁻¹' E n)) :
    let : ∀ n, IsProbabilityMeasure (rightEigenpairIntensity (W n + 1) (L n)) :=
      fun n ↦ isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos _) (by have := hL n; omega)
    let M n := conditionedEigenpairGeometryLaw (rightEigenpairIntensity (W n + 1) (L n)) (E n) (hPos n)
    ∀ {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n)) {H : ProbabilityMeasure X},
      Tendsto (fun n ↦ (M n).map (R n ∘ spectralAndBlockMasses)) atTop (𝓝 H) →
      Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (W n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSitePowerMomentVector p (W n)).comp measurable_snd)))
        atTop (𝓝 (H.prod (sphericalPowerGaussianLaw p))) := by
  intro _ M R hR H hWeak
  have hW := tendsto_widthMinusOne_of_delocalizedBlockScale W L hN hScale
  have hJoint : EigenlineSitePowerMomentJointLimit.{u, v} p W L M :=
    eigenlineSitePowerMomentJointLimit_ringConditioned p W L hW hL E hE hPos
  apply tendsto_eigenlineSitePowerMomentJointLaw_of_flat p W L (fun n ↦ by have := hL n; omega) M hJoint hR hWeak
  intro ε hε
  exact tendsto_conditionedRingEigenlineBlockFlatness (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hδ hδ'
    (by simpa only [Nat.cast_add, Nat.cast_one] using hScale) hE hBulk hA hc hFloor ε hε

end NHBandPoisson
