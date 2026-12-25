module

public import NHBandPoisson.CrossoverSourceCompactRadialEnvelope
public import NHBandPoisson.CrossoverSourceCompactChartEnergy
public import NHBandPoisson.CrossoverCompactLikelihoodMoments

/-! The full translated source has uniform exponential moments on
the same closed heat chart as the angular likelihood. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l + 1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 8500000 in
theorem exists_eventually_lintegral_exp_crossoverSourceCompactRadial_le_anchored
    (k : ℕ) (hk : 0 < k) (d : Fin k → ℂ) (hd : (Matrix.diagonal d).trace = 0)
    {T S qMax A B P : ℝ} (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 < P)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hW : ∀ j, 0 < W j) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (c : ℕ → ℂ) (hc : ∀ᶠ j in atTop, ‖c j‖ ≤ A)
    (hScale : ∀ᶠ j in atTop, W j * (Real.sqrt (W j * (l j + 1 : ℝ)))⁻¹ ≤ B) :
    let Ω j := Fin (l j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let p (j : ℕ) := (finRotate (l j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    ∃ R > (0 : ℝ), ∀ {m C : ℝ}, 0 ≤ m → m < 1 → 0 ≤ C →
      ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ ζ : G[k] → M[k], (∀ u, (ζ u).IsHermitian) →
      (∀ u, ‖ζ u‖ ≤ Real.pi / ((k : ℝ) + 1)) →
      (∀ u, ginibreAngularStepEnergy u < ε → ginibreMatrixExponential (Complex.I • ζ u) = u.val) →
      ∀ X : ∀ j, Ω j → V[k,l j],
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ R) →
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1-a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) →
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤
        C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
      ∀ (u₀ : G[k]),
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let U j (x : Ω j) (i : Fin (l j+1)) := u₀ * ginibreGroupIntervalProduct (γ j x) 0 i.val
      let e j := (Real.sqrt (W j * (l j + 1 : ℝ)))⁻¹
      let Z j (x : Ω j) := ((W j - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c j + (e j : ℂ) * d v) (U j x) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c j) (U j x) i).trace)
      let E j : Set (Ω j) := {x | (∀ i, ginibreAngularStepEnergy (x i) < ε) ∧ ginibreOrderedFinProduct x = 1}
      ∀ᶠ j in atTop, (∫⁻ x, ENNReal.ofReal (Real.exp (P * (E j).indicator (fun x ↦ ‖Z j x‖) x)) ∂ν j) ≤
        ENNReal.ofReal K := by
  intro Ω ν p a
  obtain ⟨R₁, C₁, hR₁, hC₁, hEnvelope⟩ :=
    exists_norm_crossoverSourceCompactRadialExponent_le_anchored hk d hd hA hB
  obtain ⟨R₂, hR₂, hClosure⟩ := exists_crossoverSourceCompactChart_closure k hqMax₀ hqMax
  let R := min R₁ R₂
  refine ⟨R, lt_min hR₁ hR₂, ?_⟩
  intro m C hm₀ hm hC
  let D := (C/(1-m))^2 * (((k:ℝ) * (Real.pi/2))^2)
  let J := C₁ * ((2/T) + D + 1)
  have hJ : 0 < J := by unfold J D; positivity
  obtain ⟨t₀, δ, K, ht₀', hδ, hK, hMoment⟩ :=
    exists_crossoverCompactBridge_absoluteLikelihood_le k hk (TMin := T/2) (TMax := T+1)
      (half_pos hT) (by linarith) (A := S+1) hJ hP
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro ε hε hεδ ζ hHerm hζ hLog X hX hTr hMem u₀ γ U e Z E
  have hLo := hTime.eventually_const_le (half_lt_self hT)
  have hHi := hTime.eventually_le_const (show T < T + 1 by linarith)
  filter_upwards [hl.eventually_ge_atTop 2, ht₀.eventually_le_const ht₀', hLo, hHi,
    hWidth.eventually_le_const (show S < S+1 by linarith), hWide.eventually_ge_atTop (k : ℝ), hc, hScale]
    with j hL ht' hTmin hTmax hσ hRank hCenter hScaled
  let u (x : Ω j) := (E j).indicator (fun x ↦ ‖Z j x‖) x
  have hPoint (x : Ω j) (hx : ∀ i, ginibreAngularStepEnergy (x i) < ε) :
      |u x| ≤ J * ((l j + 1 : ℝ) * t j + W j * (∑ i, (ginibreAngularStepEnergy (x i))^2) +
        ∑ i, ginibreAngularStepEnergy (x i)) := by
    by_cases hxE : x ∈ E j
    · let ξ := ginibreCyclicCoordinateMatrix (X j x)
      have hξ (i : Fin (l j+1)) : (ξ i).IsHermitian := isHermitian_ginibreCyclicCoordinateMatrix (X j x) i
      have hClosed : ginibreOrderedFinProduct (γ j x) = 1 :=
        hClosure (l j) (q j) (hq j) (X j x) (fun i ↦ (hX j x i).trans (min_le_right _ _))
          ζ x (fun _ ↦ hHerm _) (fun i ↦ hLog _ (hx i)) (hTr j x) hxE.2
      have hPhysical : ‖Z j x‖ ≤ C₁ * (1 + ∑ i, ‖ξ i‖^2) :=
        hEnvelope u₀ (l j) (by omega) (c j) hCenter ξ hξ
          (fun i ↦ (hX j x i).trans (min_le_left _ _)) hClosed (W j) (hW j) hRank hScaled
      have hEnergy : (∑ i, ‖ξ i‖^2) ≤ D * ∑ i, ginibreAngularStepEnergy (x i) :=
        sum_sq_crossoverSourceCompact_log_le_energy (p j) hm₀ hm hC x (ζ ∘ x) ξ
          (fun _ ↦ hHerm _) (fun i ↦ (hLog _ (hx i)).symm) (fun _ ↦ hζ _) (hMem j x)
      have hOne : 1 ≤ (2/T) * ((l j + 1 : ℝ) * t j) := by
        refine ((mul_le_mul_of_nonneg_left hTmin (by positivity : 0 ≤ 2/T))).trans_eq' ?_
        field_simp
      let s := (l j + 1 : ℝ) * t j + W j * (∑ i, (ginibreAngularStepEnergy (x i))^2) +
        ∑ i, ginibreAngularStepEnergy (x i)
      have hNonneg : 0 ≤ ∑ i, ginibreAngularStepEnergy (x i) :=
        Finset.sum_nonneg fun _ _ ↦ ginibreAngularStepEnergy_nonneg _
      have hsMid : 0 ≤ W j * ∑ i, (ginibreAngularStepEnergy (x i))^2 :=
        mul_nonneg (hW j).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsFirst : 0 ≤ (l j + 1 : ℝ) * t j := mul_nonneg (by positivity) (ht j).le
      have hs₀ : 0 ≤ s := add_nonneg (add_nonneg hsFirst hsMid) hNonneg
      have hs₁ : (l j + 1 : ℝ) * t j ≤ s := by unfold s; linarith only [hsMid,hNonneg]
      have hs₂ : (∑ i, ginibreAngularStepEnergy (x i)) ≤ s := by
        unfold s
        linarith only [hsFirst,hsMid]
      rw [show u x = ‖Z j x‖ from Set.indicator_of_mem hxE _, abs_of_nonneg (norm_nonneg _)]
      refine hPhysical.trans ((mul_le_mul_of_nonneg_left (add_le_add hOne hEnergy) hC₁.le).trans ?_)
      change C₁ * ((2/T) * ((l j + 1 : ℝ) * t j) + D * ∑ i, ginibreAngularStepEnergy (x i)) ≤ J * s
      calc
        _ ≤ C₁ * ((2/T) * s + D * s) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hs₁ (by positivity))
            (mul_le_mul_of_nonneg_left hs₂ (by unfold D; positivity))) hC₁.le
        _ = C₁ * (2/T+D) * s := by ring
        _ ≤ J * s := by
          unfold J
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right zero_le_one) hC₁.le) hs₀
    · rw [show u x = 0 from Set.indicator_of_notMem hxE _, abs_zero]
      refine mul_nonneg hJ.le (add_nonneg (add_nonneg (mul_nonneg (by positivity) (ht j).le)
        (mul_nonneg (hW j).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) ?_)
      exact Finset.sum_nonneg fun _ _ ↦ ginibreAngularStepEnergy_nonneg _
  have hOff (x : Ω j) (hx : ∃ i, ε ≤ ginibreAngularStepEnergy (x i)) : u x = 0 := by
    apply Set.indicator_of_notMem
    intro hxE
    obtain ⟨i,hi⟩ := hx
    exact not_lt_of_ge hi (hxE.1 i)
  have hNN (x : Ω j) : 0 ≤ u x := by
    by_cases hx : x ∈ E j
    · simp [u, hx]
    · simp [u, hx]
  have h := hMoment (t j) (W j) (ht j) ht' (hW j) hσ (l j) (by omega) hTmin hTmax ε hεδ u hPoint hOff
  simp_rw [abs_of_nonneg (hNN _)] at h
  exact h

set_option maxHeartbeats 8500000 in
theorem exists_eventually_lintegral_exp_crossoverSourceCompactRadial_le
    (k : ℕ) (hk : 0 < k) (d : Fin k → ℂ) (hd : (Matrix.diagonal d).trace = 0)
    {T S qMax A B P : ℝ} (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 < P)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t W q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hW : ∀ j, 0 < W j) (hWide : Tendsto W atTop atTop)
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hWidth : Tendsto (fun j ↦ W j * t j) atTop (𝓝 S))
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax)
    (c : ℕ → ℂ) (hc : ∀ᶠ j in atTop, ‖c j‖ ≤ A)
    (hScale : ∀ᶠ j in atTop, W j * (Real.sqrt (W j * (l j + 1 : ℝ)))⁻¹ ≤ B) :
    let Ω j := Fin (l j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let p (j : ℕ) := (finRotate (l j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    ∃ R > (0 : ℝ), ∀ {m C : ℝ}, 0 ≤ m → m < 1 → 0 ≤ C →
      ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∀ ζ : G[k] → M[k], (∀ u, (ζ u).IsHermitian) →
      (∀ u, ‖ζ u‖ ≤ Real.pi / ((k : ℝ) + 1)) →
      (∀ u, ginibreAngularStepEnergy u < ε → ginibreMatrixExponential (Complex.I • ζ u) = u.val) →
      ∀ X : ∀ j, Ω j → V[k,l j],
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ R) →
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1-a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) →
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤
        C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) →
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let U j (x : Ω j) (i : Fin (l j+1)) := ginibreGroupIntervalProduct (γ j x) 0 i.val
      let e j := (Real.sqrt (W j * (l j + 1 : ℝ)))⁻¹
      let Z j (x : Ω j) := ((W j - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c j + (e j : ℂ) * d v) (U j x) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c j) (U j x) i).trace)
      let E j : Set (Ω j) := {x | (∀ i, ginibreAngularStepEnergy (x i) < ε) ∧ ginibreOrderedFinProduct x = 1}
      ∀ᶠ j in atTop, (∫⁻ x, ENNReal.ofReal (Real.exp (P * (E j).indicator (fun x ↦ ‖Z j x‖) x)) ∂ν j) ≤
        ENNReal.ofReal K := by
  obtain ⟨R,hR,h⟩ := exists_eventually_lintegral_exp_crossoverSourceCompactRadial_le_anchored
    k hk d hd hT hqMax₀ hqMax hA hB hP l hl t W q ht ht₀ hW hWide hTime hWidth hq c hc hScale
  refine ⟨R,hR,?_⟩
  intro m C hm₀ hm hC
  obtain ⟨δ,K,hδ,hK,h⟩ := h hm₀ hm hC
  refine ⟨δ,K,hδ,hK,?_⟩
  intro ε hε hεδ ζ hHerm hζ hLog X hX hTr hMem
  simpa only [one_mul] using h ε hε hεδ ζ hHerm hζ hLog X hX hTr hMem 1

end NHBandPoisson
