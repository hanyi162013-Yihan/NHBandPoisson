module

public import NHBandPoisson.CrossoverCenterAngularWeightedDeterminant
public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment

/-! The regular compact chart retains the center angular determinant
limit under its exact clipped likelihood. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

def crossoverCenterAngularCompactLikelihood {k l : ℕ} (δ t : ℝ)
    (ζ : G[k]→M[k]) (X : (Fin (l+1)→G[k])→V[k,l]) (x : Fin (l+1)→G[k]) : ℝ :=
  ({u : Fin (l+1)→G[k] | ∀ i, ginibreAngularStepEnergy (u i)<δ}).indicator
    (fun u ↦ Real.exp (crossoverCompactChartLogAmplitude t (3/(2*t)) 0 (X u) (ζ ∘ u) u)) x

set_option maxHeartbeats 11500000 in
theorem exists_tendsto_withDensity_crossoverCenterAngularCompactDeterminant
    (k : ℕ) (hk : 0<k) {T : ℝ} (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n, Ω n→V[k,l n]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ n, Measurable (X n)) ∧
      ∀ δ, 0<δ → δ≤ε₀ →
        let μ n := (ν n).withDensity (fun x ↦ ENNReal.ofReal
          (crossoverCenterAngularCompactLikelihood δ (t n) ζ (X n) x))
        let c := Complex.exp ((-5*T*(k:ℝ)^3/24:ℝ):ℂ)
        (∀ e>0, Tendsto (fun n ↦ μ n {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved
          (ginibreCyclicCoordinateMatrix (X n x))-c‖}) atTop (𝓝 0)) ∧
        (∀ e>0, Tendsto (fun n ↦ μ n {x |
          ∃ hw : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (X n x))=1,
            e<‖crossoverCenterAngularDeterminant (ginibreCyclicCoordinateMatrix (X n x))-
              (-1:ℂ)^((k:ℤ)*crossoverSourceCircleLoopWinding
                (crossoverSourceCompactDecodedTraceLoop (X n x) hw))*c‖}) atTop (𝓝 0)) := by
  intro Ω ν
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  obtain ⟨ε,ζ,X,hε,hζ,hX,hHerm,hLog,hTr,⟨m,A,hm₀,hm,hA,hMem⟩,_,hPhase,_⟩ :=
    exists_tendsto_measureReal_crossoverCenterAngularNonlinearDeterminant_withMemory k hk hT l t ht ht₀ hTime hl
  let W n := 3/(2*t n)
  have hW (n : ℕ) : 0<W n := div_pos (by norm_num) (mul_pos (by norm_num) (ht n))
  have hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 (3/2)) := by
    apply tendsto_const_nhds.congr
    intro n
    unfold W
    field_simp [(ht n).ne']
  have hScale (n : ℕ) : W n*(1-(0:ℝ))/3=(2*t n)⁻¹ := by
    unfold W
    field_simp [(ht n).ne']
    ring
  obtain ⟨ε₀,B,hε₀,_,hB,hLikelihood⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    k hk hT (qMax:=0) le_rfl zero_lt_one hm₀ hm hA hε l t W (fun _ ↦ 0) ht ht₀ hW hTime hl
    hWidth hScale (fun _ ↦ ⟨le_rfl,le_rfl⟩) ζ hζ hHerm hLog X hX hTr hMem
  refine ⟨ε₀,ζ,X,hε₀,hζ,hX,?_⟩
  intro δ hδ hδε μ c
  obtain ⟨hSet,hSq⟩ := hLikelihood δ hδ hδε
  let Y n (x : Ω n) := ginibreCyclicCoordinateMatrix (X n x)
  have hY (n : ℕ) : Measurable (Y n) := measurable_pi_iff.mpr fun i ↦
    (((ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous).measurable).comp
      (hX n)
  let f n := crossoverCenterAngularCompactLikelihood δ (t n) ζ (X n)
  let d n (x : Ω n) := ENNReal.ofReal (f n x)
  have hF (n : ℕ) : Measurable (f n) := by
    unfold f crossoverCenterAngularCompactLikelihood
    refine Measurable.indicator (Measurable.exp ?_) (hSet n)
    exact measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) 0 (X n) (fun x ↦ ζ ∘ x) id
      (hX n) (measurable_pi_iff.mpr fun _ ↦ hζ.comp (measurable_pi_apply _)) measurable_id (hTr n)
  have hD (n : ℕ) : Measurable (d n) := (hF n).ennreal_ofReal
  have hF₀ (n : ℕ) (x : Ω n) : 0≤f n x := by
    unfold f crossoverCenterAngularCompactLikelihood
    by_cases hx : x∈{u : Ω n | ∀ i, ginibreAngularStepEnergy (u i)<δ}
    · rw [Set.indicator_of_mem hx]
      exact Real.exp_nonneg _
    · rw [Set.indicator_of_notMem hx]
  have hD₂ : ∀ᶠ n in atTop, (∫⁻ x, (d n x)^2 ∂ν n)≤ENNReal.ofReal B := by
    filter_upwards [hSq] with n hn
    have hI : Integrable (fun x ↦ (f n x)^2) (ν n) := hn.1
    have hBound : (∫ x,(f n x)^2 ∂ν n)≤B := hn.2
    simp only [d,← ENNReal.ofReal_pow (hF₀ n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x ↦ sq_nonneg (f n x))]
    exact ENNReal.ofReal_le_ofReal hBound
  have hWeighted := tendsto_scaled_withDensity_crossoverCenterAngularDeterminantPhaseRemoved ν k l Y hY c d hD
    (fun _ ↦ 1) ENNReal.one_ne_top ENNReal.ofReal_ne_top (.of_forall fun _ ↦ le_rfl) hD₂ hPhase
  have hP : ∀ e>0, Tendsto (fun n ↦ μ n {x | e<‖crossoverCenterAngularDeterminantPhaseRemoved (Y n x)-c‖}) atTop (𝓝 0) := by
    intro e he
    simpa only [μ,d,f,one_mul] using hWeighted e he
  refine ⟨hP,?_⟩
  intro e he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hP e he)
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ measure_mono ?_)
  rintro x ⟨hw,hx⟩
  let z := (k:ℤ)*crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop (X n x) hw)
  change e<‖crossoverCenterAngularDeterminant (Y n x)-(-1:ℂ)^z*c‖ at hx
  have hExact : crossoverCenterAngularDeterminant (Y n x)=(-1:ℂ)^z*crossoverCenterAngularDeterminantPhaseRemoved (Y n x) :=
    crossoverCenterAngularDeterminant_eq_windingSign_mul (X n x) hw
  rw [hExact,← mul_sub,norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul] at hx
  exact hx

end NHBandPoisson
