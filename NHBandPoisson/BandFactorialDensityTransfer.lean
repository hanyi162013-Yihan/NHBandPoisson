module

public import NHBandPoisson.BandWindowFactorialDensities

/-! If the microscopic factorial intensity has a density, its restriction
to a Borel window supplies precisely the hypotheses of the thinning estimate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology ENNReal Classical

namespace NHBandPoisson

theorem measurable_windowSubconfigurationSum (k : ℕ) (f : List ℂ → ℝ)
    (hf : ∀ l t, l.Perm t → f l = f t)
    (hF : Measurable (fun x : Fin k → ℂ ↦ f (List.ofFn x))) :
    Measurable (windowSubconfigurationSum f k) := by
  apply measurable_from_prod_countable_right
  intro n
  let G (x : ℕ → ℂ) := ∑ e : Fin k ↪ Fin n, f (List.ofFn (fun i ↦ x (e i).val))
  have hG : Measurable G := Finset.univ.measurable_fun_sum fun e _ ↦
    hF.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i).val)
  have h (x : ℕ → ℂ) : windowSubconfigurationSum f k (n,x) = G x / (k.factorial:ℝ) := by
    rw [eq_div_iff (by positivity)]
    rw [mul_comm]
    exact (sum_embeddings_eq_factorial_mul_sublistsLen (fun i : Fin n ↦ x i.val) f hf).symm
  simp_rw [h]
  exact hG.div_const _

/-- The ordered factorial intensity of a measurable tuple of points. -/
def tupleFactorialIntensity {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (Z : Ω → Fin N → ℂ) (k : ℕ) : Measure (Fin k → ℂ) :=
  ∑ e : Fin k ↪ Fin N, μ.map (fun x ↦ Z x ∘ e)

theorem tupleFactorialIntensity_univ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → Fin N → ℂ)
    (hZ : Measurable Z) (k : ℕ) :
    tupleFactorialIntensity μ Z k univ = (N.descFactorial k : ℝ≥0∞) := by
  have hE (e : Fin k ↪ Fin N) : Measurable (fun x ↦ Z x ∘ e) :=
    Measurable.of_eval (fun i ↦ hZ.eval (a := e i))
  rw [tupleFactorialIntensity,Measure.finsetSum_apply]
  simp [Measure.map_apply (hE _) MeasurableSet.univ,Fintype.card_embedding_eq]

set_option maxHeartbeats 2800000 in
theorem tupleWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin N → ℂ) (hZ : Measurable Z) {B : Set ℂ} (hB : MeasurableSet B)
    {k : ℕ} (r : (Fin k → ℂ) → ℝ) (hrM : Measurable r) (hr₀ : ∀ z, 0 ≤ r z)
    (hD : tupleFactorialIntensity μ Z k =
      (windowTupleMeasure volume k).withDensity (fun x ↦ ENNReal.ofReal (r x))) :
    HasWindowFactorialDensityAt (μ.map (fun x ↦ FinitePlanarPoisson.windowState B (Z x)))
      (volume.restrict B) k r := by
  let Y (x : Ω) := FinitePlanarPoisson.windowState B (Z x)
  have hY : Measurable Y := (FinitePlanarPoisson.measurable_windowState hB).comp hZ
  have hD' :
      (tupleFactorialIntensity μ Z k).restrict (windowTupleSet B k) =
      (windowTupleMeasure (volume.restrict B) k).withDensity (fun x ↦ ENNReal.ofReal (r x)) := by
    rw [hD,restrict_withDensity (measurableSet_windowTupleSet hB k),
      windowTupleMeasure_restrict_volume]
  constructor
  · let ψ := windowTupleMeasure (volume.restrict B) k
    have hM : Measurable (fun x ↦ ENNReal.ofReal (r x)) := (hrM).ennreal_ofReal
    apply (lintegral_ofReal_ne_top_iff_integrable (μ := ψ) (hrM).aestronglyMeasurable
      (Eventually.of_forall (hr₀))).mp
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← hD']
    exact ne_top_of_le_ne_top
      (show tupleFactorialIntensity μ Z k univ ≠ ⊤ by
        rw [tupleFactorialIntensity_univ μ Z hZ k]
        exact ENNReal.natCast_ne_top _)
      (Measure.restrict_le_self _)
  · intro f hf hF hBound
    obtain ⟨C,hC⟩ := hBound
    let τ := windowTupleSet B k
    let ψ := windowTupleMeasure (volume.restrict B) k
    let F (x : Fin k → ℂ) := f (List.ofFn x)
    let G := τ.indicator F
    have hτ : MeasurableSet τ := measurableSet_windowTupleSet hB k
    have hG : Measurable G := hF.indicator hτ
    have hGB (x : Fin k → ℂ) : ‖G x‖ ≤ max C 0 := by
      change ‖τ.indicator F x‖ ≤ max C 0
      by_cases hx : x ∈ τ
      · rw [indicator_of_mem hx,Real.norm_eq_abs]
        exact (hC _ List.length_ofFn).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx,norm_zero]
        exact le_max_right _ _
    let T (e : Fin k ↪ Fin N) (A : Ω) : Fin k → ℂ := Z A ∘ e
    have hT (e : Fin k ↪ Fin N) : Measurable (T e) :=
      measurable_pi_iff.mpr fun i ↦ hZ.eval (a := e i)
    have hI (e : Fin k ↪ Fin N) : Integrable G (μ.map (T e)) :=
      Integrable.of_bound hG.aestronglyMeasurable _ (Eventually.of_forall hGB)
    have hI' (e : Fin k ↪ Fin N) :
        Integrable (fun A ↦ G (T e A)) μ := (hI e).comp_measurable (hT e)
    let D (A : Ω) := ∑ e : Fin k ↪ Fin N, G (T e A)
    have hDI : Integrable D μ := integrable_finsetSum _ fun e _ ↦ hI' e
    have hSum (A : Ω) :
        (k.factorial:ℝ) * windowSubconfigurationSum f k (Y A) = D A := by
      change (k.factorial:ℝ)*windowSubconfigurationSum f k (FinitePlanarPoisson.windowState B (Z A)) =
        ∑ e : Fin k ↪ Fin N, G (T e A)
      rw [factorial_mul_windowSubconfigurationSum B (Z A) k f hf,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      have h : T e A ∈ τ ↔ ∀ i, Z A (e i) ∈ B := by simp [τ,windowTupleSet,T]
      by_cases he : ∀ i, Z A (e i) ∈ B
      · simp only [ite_eq_left he,G,indicator_of_mem (h.mpr he)]
        rfl
      · simp only [ite_eq_right he,G,indicator_of_notMem (fun h' ↦ he (h.mp h'))]
    have hE (A : Ω) :
        windowSubconfigurationSum f k (Y A) = D A / (k.factorial:ℝ) := by
      exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (hSum A))
    have hM : Measurable (windowSubconfigurationSum f k) := measurable_windowSubconfigurationSum k f hf hF
    change Integrable (windowSubconfigurationSum f k) (μ.map Y) ∧ _
    refine ⟨(integrable_map_measure hM.aestronglyMeasurable hY.aemeasurable).mpr ?_,?_⟩
    · exact (hDI.div_const _).congr (Eventually.of_forall fun A ↦ (hE A).symm)
    · change (∫ p, windowSubconfigurationSum f k p ∂μ.map Y) = _
      rw [integral_map hY.aemeasurable hM.aestronglyMeasurable]
      simp_rw [hE]
      rw [integral_div]
      dsimp only [D]
      rw [integral_finsetSum _ (fun e _ ↦ hI' e)]
      congr 1
      calc
        _ = ∑ e : Fin k ↪ Fin N, ∫ x, G x ∂μ.map (T e) :=
          Finset.sum_congr rfl fun e _ ↦ (integral_map (hT e).aemeasurable hG.aestronglyMeasurable).symm
        _ = ∫ x, G x ∂tupleFactorialIntensity μ Z k :=
          (integral_finsetSum_measure fun e _ ↦ hI e).symm
        _ = ∫ x, F x ∂ψ.withDensity (fun x ↦ ENNReal.ofReal (r x)) := by
          change (∫ x, τ.indicator F x ∂tupleFactorialIntensity μ Z k) = _
          rw [integral_indicator hτ,hD']
        _ = _ := by
          rw [integral_withDensity_eq_integral_toReal_smul (hrM).ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          simp only [ENNReal.toReal_ofReal (hr₀ _),smul_eq_mul,F,mul_comm,ψ]


set_option maxHeartbeats 2800000 in
theorem bandWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    {k : ℕ} (r : (Fin k → ℂ) → ℝ)
    (hrM : Measurable r)
    (hr₀ : ∀ z, 0 ≤ r z)
    (hD : bandSpectralFactorialIntensity μ k s a =
      (windowTupleMeasure volume k).withDensity (fun x ↦ ENNReal.ofReal (r x))) :
    HasWindowFactorialDensityAt (bandWindowStateLaw μ s a B) (volume.restrict B) k r := by
  let Z (A : BandMatrix W L) (j : BandEigenvalueIndex W L) := (s:ℂ)*(orderedEigenvalues A j-a)
  exact tupleWindowStateLaw_hasWindowFactorialDensityAt_of_withDensity μ Z
    (measurable_scaledBandEigenvalues s a) hB r hrM hr₀ hD

end NHBandPoisson
