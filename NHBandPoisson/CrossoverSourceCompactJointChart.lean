module

public import NHBandPoisson.CrossoverSourceCompactPathTightness
public import NHBandPoisson.CrossoverSourceCompactLogConjugation
public import NHBandPoisson.CrossoverCompactDecodedReferenceLimit
public import NHBandPoisson.CrossoverCompactChartDecodedPath
public import NHBandPoisson.GinibreCyclicChartInverseMap

/-! One regular compact chart can meet externally chosen bounds on
the physical radius, clipped logarithm, and heat cutoff. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "," l "]" => (Fin (l + 1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 8000000 in
theorem exists_crossoverSourceCompact_jointChart
    (k : ℕ) (hk : 0 < k) {T qMax RMax sMax δMax : ℝ}
    (hT : 0 < T) (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1)
    (hRMax : 0 < RMax) (hsMax : 0 < sMax) (hδMax : 0 < δMax)
    (l : ℕ → ℕ) (t q : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hq : ∀ j, q j ∈ Icc (0 : ℝ) qMax) :
    let Ω j := Fin (l j + 1) → G[k]
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let p (j : ℕ) := (finRotate (l j + 1)).symm
    let a j := ginibreAngularIncrementWeight (q j)
    ∃ (P : ProbabilityMeasure C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k)))
      (e m C : ℝ) (ζ : G[k] → M[k]) (X : ∀ j, Ω j → V[k,l j]),
      (∀ᵐ f ∂(P : Measure C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))),
        ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k))) ∧
      0 < e ∧ e ≤ δMax ∧ 0 < m ∧ m < 1 ∧ 0 < C ∧ Measurable ζ ∧
      (∀ u, (ζ u).IsHermitian) ∧ (∀ u, ‖ζ u‖ ≤ sMax) ∧
      (∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ) ∧
      (∀ u, ginibreAngularStepEnergy u < e → ζ u = ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u) = u.val) ∧
      (∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (n : ℝ≥0∞) η ∧ eLpNorm ζ (n : ℝ≥0∞) η ≤ ENNReal.ofReal (B * Real.sqrt t)) ∧
      ∃ hX : ∀ j, Measurable (X j),
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤ RMax) ∧
      (∀ j x, ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) =
        ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      (∀ j x, ginibreCyclicIncrementTransfer (p j) (a j) (1 - a j)
        (ginibreCyclicCoordinateMatrix (X j x)) = ζ ∘ x) ∧
      (∀ j x i, ‖ginibreCyclicCoordinateMatrix (X j x) i‖ ≤
        C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i) ∧
      let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
      let hγ (j : ℕ) : Measurable (γ j) := measurable_crossoverCompactDecodedChartIncrements.comp (hX j)
      Tendsto (fun j ↦
        let : IsProbabilityMeasure (ν j) := isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
        observationLaw (ν j) ((measurable_crossoverCompactBridgeInterpolatedPath (l j)).comp (hγ j)))
        atTop (𝓝 P) := by
  intro Ω ν p a
  let L := l
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  obtain ⟨P, R, s, hP, hR, hs, hDecoded⟩ := exists_tendsto_crossoverCompactDecodedReferenceLaw k hk hqMax₀ hqMax hT
  obtain ⟨P₀, hP₀, hSupport, _⟩ := exists_crossoverCompactBridgeLoopLimit k hk hT
  have heq : P₀ = P := eq_of_crossoverCompactBridgeHasSchedules k hT hP₀ hP
  have hSupport' : ∀ᵐ f ∂(P : Measure C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))),
      ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k)) := by
    rw [← heq]
    exact hSupport.mono fun _ hf ↦ hf.1
  obtain ⟨r, s₀, m, C, _, hrR, hs₀, hm₀, hm, hC, hInv⟩ :=
    exists_ginibreCyclicChartInverseMap k hk hqMax₀ hqMax (lt_min hR hRMax)
  obtain ⟨u, hu, hConj⟩ := exists_crossoverSourceCompactLog_conj_radius k
  let S₀ := min sMax (min s₀ (min s u))
  have hS₀ : 0 < S₀ := lt_min hsMax (lt_min hs₀ (lt_min hs hu))
  obtain ⟨e₀, ζ, he₀, heMax, hζ, _, hHerm, hLog, hZero, hCut, hMom⟩ :=
    exists_ginibreSpectralHeatLog_moments k hk δMax S₀ hδMax hS₀
  have hCutMax (v : G[k]) : ‖ζ v‖ ≤ sMax := (hCut v).trans (min_le_left _ _)
  have hCut' (v : G[k]) : ‖ζ v‖ ≤ min s₀ (min s u) := (hCut v).trans (min_le_right _ _)
  have hCut₀ (v : G[k]) : ‖ζ v‖ ≤ s₀ := (hCut' v).trans (min_le_left _ _)
  have hCutS (v : G[k]) : ‖ζ v‖ ≤ s := (hCut' v).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hConj' := hConj e₀ ζ hLog hZero (fun v ↦ (hCut' v).trans ((min_le_right _ _).trans (min_le_right _ _)))
  choose X₀ hX₀ hInv₀ using fun j ↦ hInv (L j) (q j) (hq j)
  let B₀ j : Set (Fin (L j + 1) → M[k]) := {z | ∀ i, (z i).IsHermitian ∧ ‖z i‖ ≤ s₀}
  let z j (x : Ω j) : B₀ j := ⟨ζ ∘ x, fun i ↦ ⟨hHerm _, hCut₀ _⟩⟩
  let X j (x : Ω j) := X₀ j (z j x)
  have hX (j : ℕ) : Measurable (X j) := by
    let : OpensMeasurableSpace (Fin (L j + 1) → M[k]) :=
      inferInstanceAs (OpensMeasurableSpace (Fin (L j + 1) → Fin k → Fin k → ℂ))
    let : OpensMeasurableSpace (B₀ j) := Subtype.opensMeasurableSpace _
    apply (hX₀ j).measurable.comp
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  let ξ j (x : Ω j) := ginibreCyclicCoordinateMatrix (X j x)
  have hTr (j : ℕ) (x : Ω j) : ginibreCyclicIncrementTransfer (p j) (a j) (1-a j) (ξ j x) = ζ ∘ x :=
    (hInv₀ j (z j x)).2.2.2.1
  have hTr' (j : ℕ) (x : Ω j) :
      ginibreCyclicCoordinateTransfer (p j) (a j) (1 - a j) (X j x) = ginibreCyclicCoordinateEncode (ζ ∘ x) :=
    (hInv₀ j (z j x)).2.1
  have hBound (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) : ‖ξ j x i‖ ≤ R :=
    ((hInv₀ j (z j x)).1 i).trans (hrR.trans (min_le_left _ _))
  have hMem (j : ℕ) (x : Ω j) (i : Fin (L j + 1)) :
      ‖ξ j x i‖ ≤ C * ginibreGeometricMemory (p j) m (fun v ↦ ‖ζ (x v)‖) i :=
    (hInv₀ j (z j x)).2.2.2.2.1 i
  have hξ (j : ℕ) : Measurable (ξ j) := measurable_pi_iff.mpr fun i ↦
    (((ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous).measurable).comp
      (hX j)
  let γ j (x : Ω j) := crossoverCompactDecodedChartIncrements (X j x)
  have hγ (j : ℕ) : Measurable (γ j) := measurable_crossoverCompactDecodedChartIncrements.comp (hX j)
  have hWeak : Tendsto (fun j ↦ observationLaw (ν j)
      ((measurable_crossoverCompactBridgeInterpolatedPath (L j)).comp (hγ j))) atTop (𝓝 P) :=
    hDecoded hm₀.le hm hC L t q ht ht₀ hTime (.of_forall hq) he₀ (fun _ ↦ ζ)
      (fun _ v ↦ ⟨hHerm v, hCutS v⟩) (fun _ v hv ↦ (hLog v hv).2) (fun _ ↦ hZero)
      ξ hξ (fun j x i ↦ isHermitian_ginibreCyclicCoordinateMatrix (X j x) i) hBound hTr hMem
  refine ⟨P,e₀,m,C,ζ,X,hSupport',he₀,heMax,hm₀,hm,hC,hζ,hHerm,hCutMax,hConj',hLog,
    ?_,hX,?_,hTr',hTr,hMem,hWeak⟩
  · intro n hn
    obtain ⟨B, hB, H⟩ := hMom n hn
    exact ⟨B, hB.le, fun t ht ht' ↦ (H t ht ht').2⟩
  · exact fun j x i ↦ ((hInv₀ j (z j x)).1 i).trans (hrR.trans (min_le_right _ _))

end NHBandPoisson
