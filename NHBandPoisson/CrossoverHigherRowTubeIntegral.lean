module

public import NHBandPoisson.CrossoverCoupledShearCorrectionMeasurable
public import NHBandPoisson.CrossoverFrameFrozenDriverLaw

/-! Integrating over the random frozen data retains the one-correction
bound on any fixed transfer tube. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

def crossoverHigherRowCorrectionSum {k h n : ℕ} (K : Matrix J[n] J[n] ℂ) (s : ℝ)
    (e f g : J[n] → J[n]) (b : I[k]) (c d : I[h]) (p : A[k,n] × (Z[k,n] × Z[h,n])) : ℝ :=
  ∑ i, crossoverCoupledShearSiteCorrection K p.1.2 p.1.1 s p.2.1 (e i) b *
    ((s * crossoverUnrestrictedShearComponents p.2.2 c (f i)) *
      (s * crossoverUnrestrictedShearComponents p.2.2 d (g i)))

theorem measurable_crossoverHigherRowCorrectionSum {k h n : ℕ}
    (K : Matrix J[n] J[n] ℂ) (s : ℝ) (e f g : J[n] → J[n]) (b : I[k]) (c d : I[h]) :
    Measurable (crossoverHigherRowCorrectionSum K s e f g b c d) := by
  apply Finset.measurable_sum
  intro i _
  have h (b : I[h]) (j : J[n]) :
      Measurable (fun z : Z[h,n] ↦ s * crossoverUnrestrictedShearComponents z b j) :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : J[n] ↦ ℝ) j).continuous.measurable.comp
      ((measurable_pi_apply b).comp (continuous_crossoverUnrestrictedShearComponents h n).measurable))).const_mul _
  exact ((measurable_crossoverCoupledShearSiteCorrection K s (e i) b).comp
    (measurable_fst.prodMk measurable_snd.fst)).mul
    (((h c (f i)).mul (h d (g i))).comp measurable_snd.snd)

theorem ginibreFrameClosingRowWeight_bounds_on_frozen_tube {k n : ℕ}
    (p : A[k,n]) {T : ℝ} (hT : crossoverFrozenShearTransferHeight p ≤ T) :
    let E := ginibreFrameClosingRowWeight p.2 p.1
    (∀ i, ‖E i‖ ≤ (k : ℝ) * (2 + Real.exp T)) ∧
      ‖(ginibreFrameMeanWeight E)⁻¹‖ ≤
        (k : ℝ) * ((k.factorial : ℝ) * (2 + Real.exp T) ^ k * Real.exp (T * k)) := by
  intro E
  obtain ⟨hEntry, hDiag⟩ := ginibreFrameClosingRowWeight_transferTube p.2 p.1
  have he : Real.exp (crossoverFrozenShearTransferHeight p) ≤ Real.exp T := Real.exp_le_exp.mpr hT
  have hA (i : J[n]) (b c : Fin k) : ‖(E i - 1) b c‖ ≤ Real.exp T + 1 :=
    (hEntry i b c).trans (add_le_add_left he 1)
  have hD (i : J[n]) (b : Fin k) : -T ≤ ginibreFrameClosingRowWeightExponent p.2 p.1 i b :=
    (neg_le_neg hT).trans (hDiag i b)
  simpa only [show 1 + (Real.exp T + 1) = 2 + Real.exp T by ring] using
    ginibreFrameClosingRowWeight_opNorm_bounds (by positivity : 0 ≤ Real.exp T + 1) p.2 p.1 hA hD

set_option maxHeartbeats 11500000 in
theorem exists_lintegral_crossoverHigherRowCorrection_on_tube_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h n : ℕ} {q W : ℝ} (_hq : 0 ≤ q) (_hBulk : q ≤ 1 - δ) (_hn : 1 ≤ n) (_hW : 0 < W)
        (e : J[n] → J[n]) (f g : Equiv.Perm J[n]) (b : I[k]) (c d : I[h]) (_hcd : c ≠ d)
        (θ : Measure A[k,n]) [IsProbabilityMeasure θ],
        let K := ginibreCyclicComplexRowCovariance n q W
        let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
        let ν := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := h) K)
        let F (p : A[k,n] × (Z[k,n] × Z[h,n])) := ∑ i,
          crossoverCoupledShearSiteCorrection K p.1.2 p.1.1 (Real.sqrt W) p.2.1 (e i) b *
          ((Real.sqrt W * crossoverUnrestrictedShearComponents p.2.2 c (f i)) *
            (Real.sqrt W * crossoverUnrestrictedShearComponents p.2.2 d (g i)))
        (∫⁻ p, if crossoverFrozenShearTransferHeight p.1 ≤ T then ENNReal.ofReal |F p / Real.sqrt W|
          else 0 ∂θ.prod (μ.prod ν)) ≤ ENNReal.ofReal (C / Real.sqrt W) := by
  let H : ℝ := (k : ℝ) * (2 + Real.exp T)
  let D : ℝ := (k : ℝ) * ((k.factorial : ℝ) * (2 + Real.exp T) ^ k * Real.exp (T * k))
  let V : ℝ := (12 / δ ^ 2) ^ 2
  let R : ℝ := V * H / (3 / 2 * (D ^ 2)⁻¹)
  let C : ℝ := ((k : ℝ) * V * H ^ 2 + (2 * k : ℝ) * ((V / 2) ^ 2 * R ^ 2)) / 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Nat.cast_pos.mpr hk) (by positivity [Nat.factorial_pos k])
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h n q W hq hBulk hn hW e f g b c d hcd θ hθ K μ ν F
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν gaussianProperComplex; infer_instance
  let s := Real.sqrt W
  let X (i : J[n]) (z : Z[h,n]) :=
    (s * crossoverUnrestrictedShearComponents z c (f i)) *
      (s * crossoverUnrestrictedShearComponents z d (g i))
  let A := A[k,n] × (Z[k,n] × Z[h,n])
  let G (p : A) := if crossoverFrozenShearTransferHeight p.1 ≤ T then ENNReal.ofReal |F p / s| else 0
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hF : Measurable F := measurable_crossoverHigherRowCorrectionSum K s e f g b c d
  have hG : Measurable G :=
    Measurable.ite (measurableSet_le (measurable_crossoverFrozenShearTransferHeight.comp measurable_fst)
      measurable_const) (continuous_abs.measurable.comp (hF.div_const s)).ennreal_ofReal measurable_const
  have hX (i : J[n]) : MemLp (X i) 2 ν := by
    classical
    let u (j : J[n]) : ℝ := if j = i then 1 else 0
    have hForm := (integral_sq_crossoverFreeShearProductForm_le hq hδ hδ' hBulk hn hW c d hcd f g u).1
    have he : (fun z : Z[h,n] ↦ ∑ j, u j * X j z) = X i := by
      funext z
      simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact he ▸ hForm
  change (∫⁻ p, G p ∂θ.prod (μ.prod ν)) ≤ ENNReal.ofReal (C / s)
  rw [lintegral_prod G hG.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : A[k,n], ENNReal.ofReal (C / s) ∂θ := by
      apply lintegral_mono
      intro p
      by_cases hp : crossoverFrozenShearTransferHeight p ≤ T
      · have hTube := ginibreFrameClosingRowWeight_bounds_on_frozen_tube p hp
        have hI (i : J[n]) : Integrable (fun z : Z[k,n] × Z[h,n] ↦
            crossoverCoupledShearSiteCorrection K p.2 p.1 s z.1 (e i) b * X i z.2) (μ.prod ν) := by
          have hY : MemLp (fun z ↦ crossoverCoupledShearSiteCorrection K p.2 p.1 s z (e i) b) 2 μ :=
            memLp_crossoverCoupledShearSiteCorrection K hK p.2 p.1 s (e i) b 2 (by norm_num)
          exact (memLp_two_crossover_prod_mul hY (hX i)).integrable (by norm_num)
        have hAbs : Integrable (fun z ↦ |F (p, z) / s|) (μ.prod ν) :=
          ((integrable_finsetSum _ fun i _ ↦ hI i).div_const _).abs
        simp only [G, hp, ite_true]
        rw [← ofReal_integral_eq_lintegral_ofReal hAbs (ae_of_all _ fun _ ↦ abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hBound := integral_abs_crossoverCoupledShearSingleCorrection_higherRow_le
          hq hδ hδ' hBulk hk hn hW hH hD p.2 p.1 hTube.1 hTube.2 e f g b c d hcd
        refine hBound.trans_eq ?_
        unfold C
        rw [div_div]
      · simp [G, hp]
    _ = _ := by simp

end NHBandPoisson
