module

public import NHBandPoisson.CrossoverPositiveDefectSectorIntegral

/-! The defect-sector integrals in free triangular coordinates are
the exact positive likelihood on the closed quadratic reference. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem crossoverPositiveClosedHaarWeight_eq_exact (W : ℕ) (q : ℝ) (y : X) :
    crossoverPositiveClosedHaarWeight (W:ℝ) q y =
      ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (y i))) *
        ginibreFrameExactPositiveWeight W q y := by
  let x := ginibreFrameCloseCoordinates y
  let H := ginibreFrameUnitPath n 1 y
  let e := finRotate (n+1)
  have hInc (i : Fin (n+1)) :
      (frameMassIncrement e H i).val=ginibreFrameTriangular (x i) :=
    ginibreFrameCloseCoordinates_increment y i
  have hTerm (i : Fin (n+1)) :
      ginibreFramePairAction q (x i,x (e.symm i)) =
        Real.log (frameMassIncrementAverage e H i).det.re +
          q*((frameMassIncrementAverage e H i)⁻¹.trace.re-Fintype.card (Fin (k+1))) := by
    have h := ginibrePositiveLocalAction_eq_frameMassTerm e H i q
    rw [ginibrePositiveLeftGramDeviation,ginibrePositiveRightGramDeviation,frameMassGram,hInc,hInc] at h
    exact h
  unfold ginibreFrameExactPositiveWeight crossoverPositiveClosedHaarWeight
  dsimp only
  rw [anchoredConeField_ginibreFrameHaarPath,ginibrePositiveFrameConeWeight,
    frameMassMarkedAction_eq_increments,sum_crossoverPositivePairAction]
  change ENNReal.ofReal (Real.exp ((∑ i, ginibreFrameHaarLogDensity (y i))-
    (W:ℝ)*∑ i, ginibreFramePairAction q (x i,x (e.symm i)))) = _
  simp only [hTerm,sub_eq_add_neg,neg_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl

theorem measurable_crossoverPositiveClosedHaarWeight (W : ℕ) (q : ℝ) :
    Measurable (crossoverPositiveClosedHaarWeight (k := k) (n := n) (W:ℝ) q) := by
  rw [show crossoverPositiveClosedHaarWeight (k := k) (n := n) (W:ℝ) q =
    (fun y : X ↦ ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (y i))) *
      ginibreFrameExactPositiveWeight W q y) from funext (crossoverPositiveClosedHaarWeight_eq_exact W q)]
  exact ((Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
    continuous_ginibreFrameHaarLogDensity.measurable.comp (measurable_pi_apply i))).ennreal_ofReal).mul
      (measurable_ginibreFrameExactPositiveWeight W q)

theorem ginibreFrameClosedLikelihood_eq_quadratic_mul_remainder (W : ℕ) (q : ℝ) (u : U) :
    ginibreFrameClosedLikelihood W q (ginibreFrameTangentFreeCoordinates u) =
      ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W u) *
        ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u)) := by
  rw [ginibreFrameClosedLikelihood_eq_exp]
  dsimp only
  rw [ginibreFrameAdditiveCloseCoordinates_tangent,
    ginibreFrameSuccessiveClosure_jacobian_eq_diagonal]
  symm
  unfold ginibreFrameQuadraticLikelihood
  rw [ENNReal.ofReal_mul (ginibreFrameDiagonalJacobian_pos _).le,mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,
    ginibreFrameQuadraticClosureCost_eq]
  congr 3
  unfold ginibreFrameExactClosedRemainder ginibreFrameClosedTangentField
  ring

set_option maxHeartbeats 5000000 in
theorem lintegral_crossoverPositiveClosedHaarWeight_on_eq_quadratic (W : ℕ) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    {S : Set X} (hS : MeasurableSet S) :
    let T (u : U) := (ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameTangentFreeCoordinates u)).1
    (∫⁻ y in S, crossoverPositiveClosedHaarWeight (W:ℝ) q y) =
      ginibreFrameTangentFreePartition (k+1) n q W *
        (∫⁻ u in T ⁻¹' S, ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))
          ∂ginibreFrameQuadraticTangentMeasure k n q W) := by
  intro T
  let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
  let Z := ginibreFrameTangentFreePartition (k+1) n q W
  let V (x : X) := (ginibreFrameSuccessiveClosure n (k+1) x).1
  let R (u : U) := ginibreFrameTangentFreeCoordinates u
  let f := S.indicator (ginibreFrameExactPositiveWeight W q)
  let g := ginibreFrameTangentFreeWeight (k := k+1) (n := n) q W
  let Y (u : U) := ENNReal.ofReal (ginibreFrameQuadraticLikelihood q W u)
  let Q (u : U) := ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreFrameExactClosedRemainder q u))
  let L (x : X) := ginibreFrameClosedLikelihood W q x * (V ⁻¹' S).indicator (fun _ ↦ 1) x
  have hf : Measurable f := (measurable_ginibreFrameExactPositiveWeight W q).indicator hS
  have hR : Measurable R := measurable_ginibreFrameTangentFreeCoordinates
  have hV : Measurable V := (measurable_ginibreFrameSuccessiveClosure n (k+1)).fst
  have hL : Measurable L := (measurable_ginibreFrameClosedLikelihood W q).mul
    (measurable_const.indicator (hV hS))
  have hY : Measurable Y := (measurable_ginibreFrameQuadraticLikelihood q W).ennreal_ofReal
  have hQ : Measurable Q := (Real.continuous_exp.measurable.comp
    ((measurable_ginibreFrameExactClosedRemainder q).const_mul _)).ennreal_ofReal
  have hTS : MeasurableSet (T ⁻¹' S) := (hV.comp hR) hS
  have hg : Measurable g := measurable_ginibreFrameTangentFreeWeight q W
  obtain ⟨hZ₀,hZ₁,hLaw⟩ := ginibreFrameTangentFreeDensity (k := k+1) (n := n) (W := (W:ℝ))
    hq hδ hδ₁ hBulk (by exact_mod_cast hW)
  have h₁ : (∫⁻ y in S, crossoverPositiveClosedHaarWeight (W:ℝ) q y) =
      ∫⁻ x, (ginibreFrameSuccessiveClosure n (k+1) x).2*f (V x) := by
    rw [← lintegral_ginibreFrameHaar_eq_successiveClosure n (k+1) hf,← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S <;> simp [f,hx,crossoverPositiveClosedHaarWeight_eq_exact]
  have h₂ : (∫⁻ x, (ginibreFrameSuccessiveClosure n (k+1) x).2*f (V x)) =
      Z*(∫⁻ u, L (R u) ∂μ) := by
    rw [← lintegral_map (μ := μ) hL hR,hLaw,lintegral_smul_measure,smul_eq_mul,
      ← mul_assoc,ENNReal.mul_inv_cancel hZ₀ hZ₁,one_mul,
      lintegral_withDensity_eq_lintegral_mul _ hg hL]
    apply lintegral_congr
    intro x
    let s := ginibreFrameSuccessiveClosure n (k+1) x
    have h₀ : g x ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hFin : g x ≠ ⊤ := ENNReal.ofReal_ne_top
    by_cases hx : V x ∈ S
    · change s.2*f (V x) = g x*L x
      have hTest : x ∈ V ⁻¹' S := hx
      rw [show f (V x) = ginibreFrameExactPositiveWeight W q (V x) from indicator_of_mem hx _]
      unfold L
      rw [indicator_of_mem hTest,mul_one]
      change s.2*ginibreFrameExactPositiveWeight W q (V x) =
        g x*((s.2*ginibreFrameExactPositiveWeight W q (V x))/(g x))
      rw [div_eq_mul_inv,mul_left_comm (g x),ENNReal.mul_inv_cancel h₀ hFin,mul_one]
    · have hTest : x ∉ V ⁻¹' S := hx
      simp [L,f,hx,hTest]
  have h₃ : (∫⁻ u, L (R u) ∂μ) =
      ∫⁻ u in T ⁻¹' S, Q u ∂ginibreFrameQuadraticTangentMeasure k n q W := by
    change _ = ∫⁻ u in T ⁻¹' S, Q u ∂μ.withDensity Y
    rw [← lintegral_indicator hTS,lintegral_withDensity_eq_lintegral_mul _ hY (hQ.indicator hTS)]
    apply lintegral_congr
    intro u
    by_cases ht : T u ∈ S
    · have hr : R u ∈ V ⁻¹' S := ht
      have hu : u ∈ T ⁻¹' S := ht
      unfold L
      rw [indicator_of_mem hr,mul_one,ginibreFrameClosedLikelihood_eq_quadratic_mul_remainder]
      change _ = Y u*(T ⁻¹' S).indicator Q u
      rw [indicator_of_mem hu]
    · have hr : R u ∉ V ⁻¹' S := ht
      have hu : u ∉ T ⁻¹' S := ht
      change L (R u) = Y u*(T ⁻¹' S).indicator Q u
      simp [L,hr,hu]
  rw [h₁,h₂,h₃]

end NHBandPoisson
