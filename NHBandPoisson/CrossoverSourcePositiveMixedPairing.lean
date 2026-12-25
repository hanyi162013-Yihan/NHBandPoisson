module

public import NHBandPoisson.CrossoverSourcePositiveAnchoredLimit
public import NHBandPoisson.CrossoverSourcePositivePhysicalTube
public import NHBandPoisson.CrossoverSourcePositiveSmoothedCross

/-! The exact linear pairing with a traceless positive source vanishes
in probability under the normalized critical-width reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

def crossoverSourcePositiveMixedPairing {k l : ℕ} (T : M[k+1]) (u : U[k+1,l]) : ℂ :=
  let F := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
  ginibreSchurFramePairing F (frameMassThreePointAverage (finRotate (l+1)) F) T 1

set_option maxHeartbeats 9300000 in
theorem tendsto_measureReal_crossoverSourcePositive_mixedPairing_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (T : M[k+1]) (hT : T.trace = 0) (c : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hCoeff : ∀ᶠ n in atTop, ‖c n‖ ≤ A) {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    Tendsto (fun n ↦ (μ n).real {u | ε < |(c n*crossoverSourcePositiveMixedPairing T u).re|}) atTop (𝓝 0) := by
  intro μ
  let M₀ (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (M₀ n : Measure U[k+1,l n]))
  let d (n : ℕ) : ℂ := (((l n+1:ℝ)/W n:ℝ):ℂ)*crossoverSourcePositiveRingScalar (k+1) (l n) (q n)
  let K := (k+1:ℝ)*A*‖T‖+1
  have hK : 0 < K := by unfold K; positivity
  apply tendsto_order.2
  refine ⟨fun _ hp ↦ .of_forall fun _ ↦ hp.trans_le measureReal_nonneg,?_⟩
  intro p hp
  have hp' : 0 < p/4 := by positivity
  obtain ⟨B,hB,hTube⟩ := exists_crossoverSourcePositive_anchoredPrefix_tube q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hp'
  obtain ⟨r,C,hr,hC,hPhysical⟩ := exists_crossoverSourcePositive_physicalTube k hB
  let P := Real.sqrt (k+1:ℝ)*B^2
  have hP : 0 < P := by unfold P; positivity
  let α := (ε/(2*K))/(P/9)
  let β := (ε/(2*K))/C^6
  have hα : 0 < α := by unfold α; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hCross := tendsto_measureReal_crossoverSourcePositive_anchoredCross_gt q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hα
  have hCubic := tendsto_measureReal_crossoverSourcePositive_cubicTail q hq₀ hδ hδ' hq hBulk hQL
    l hL W hW hWide hτ hRatio k hFin hβ hr
  filter_upwards [hTube,hCross.eventually_le_const hp',hCubic.eventually_le_const hp',hCoeff] with n hTubeN hCrossN hCubicN hCoeffN
  let e := finRotate (l n+1)
  let s (u : U[k+1,l n]) (i : Fin (l n+1)) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)
  let E : Set U[k+1,l n] := {u | ∃ i, B < ‖ginibreFrameAnchoredPrefix u i‖ ∨ B < ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖}
  let F : Set U[k+1,l n] := {u | α < ‖crossoverRingFrameCrossQuadratic e
    (ginibreFrameSiteMass (ginibreFrameAnchoredPrefix u))-d n • (1:M[k+1])‖}
  let G : Set U[k+1,l n] := {u | (∃ i, r < s u i) ∨ β < ∑ i, (s u i+s u (e i)+s u (e.symm i))^3}
  calc
    _ ≤ (μ n).real ((E∪F)∪G) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro u hu
      by_contra h
      have hG : ∀ i, ‖ginibreFrameAnchoredPrefix u i‖ ≤ B := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inl (Or.inl ⟨i,Or.inl hi⟩))
      have hGi : ∀ i, ‖(ginibreFrameAnchoredPrefix u i)⁻¹‖ ≤ B := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inl (Or.inl ⟨i,Or.inr hi⟩))
      have hs : ∀ i, s u i ≤ r := fun i ↦ le_of_not_gt fun hi ↦ h (Or.inr (Or.inl ⟨i,hi⟩))
      have hTail : ∑ i, (s u i+s u (e i)+s u (e.symm i))^3 ≤ β := le_of_not_gt fun ht ↦ h (Or.inr (Or.inr ht))
      let X := ginibreFrameSiteMass (ginibreFramePhysicalPrefix u)
      let S := frameMassThreePointAverage e X
      let Q := crossoverRingFrameCrossQuadratic e X
      let Z := (∑ i, X i*(S i)⁻¹) - ((l n+1:ℕ):ℂ) • (1:M[k+1])
      let Z₀ := Z+(1/9:ℂ) • (d n • (1:M[k+1]))
      have hPhy := hPhysical u hG hGi hs
      have hLocal (i : Fin (l n+1)) :
          ‖crossoverRingFrameDifference e X i‖+‖crossoverRingFrameDifference e X (e i)‖+
            ‖crossoverRingFrameDifference e X (e.symm i)‖ ≤ C*(s u i+s u (e i)+s u (e.symm i)) := by
        rw [mul_add,mul_add]
        exact add_le_add (add_le_add (hPhy i).2.2.2.2 (hPhy (e i)).2.2.2.2) (hPhy (e.symm i)).2.2.2.2
      have hSmoothed : ‖Z+(1/9:ℂ) • Q‖ ≤ C^6*β := by
        have hBound := norm_crossoverRingFrameCross_sub_quadratic_le_cubic e X hC.le
          (fun i ↦ (hPhy i).1) (fun i ↦ (hPhy i).2.2.1) (fun i ↦ (hPhy i).2.1) (fun i ↦ (hPhy i).2.2.2.1)
        refine (show ‖Z+(1/9:ℂ) • Q‖ ≤ _ by simpa only [Fintype.card_fin,Z,Q,S] using hBound).trans ?_
        calc
          _ ≤ C^3*(∑ i, (C*(s u i+s u (e i)+s u (e.symm i)))^3) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (by positivity) (hLocal i) 3) (by positivity)
          _ = C^6*∑ i, (s u i+s u (e i)+s u (e.symm i))^3 := by
            simp only [mul_pow,← Finset.mul_sum]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hTail (by positivity)
      have hCentered : ‖Q-d n • (1:M[k+1])‖ ≤ P*α := by
        refine (norm_crossoverSourcePositive_physicalCross_sub_le u (d n) hB.le hG hGi).trans ?_
        exact mul_le_mul_of_nonneg_left (le_of_not_gt fun ha ↦ h (Or.inl (Or.inr ha))) hP.le
      have hZ : ‖Z₀‖ ≤ ε/K := by
        have hEq : Z₀ = (Z+(1/9:ℂ) • Q) - (1/9:ℂ) • (Q-d n • (1:M[k+1])) := by
          unfold Z₀
          simp only [smul_sub]
          abel
        rw [hEq]
        have hCentered' : ‖(1/9:ℂ) • (Q-d n • (1:M[k+1]))‖ ≤ (1/9:ℝ)*(P*α) := by
          rw [norm_smul,show ‖(1/9:ℂ)‖ = 1/9 by norm_num]
          exact mul_le_mul_of_nonneg_left hCentered (by norm_num)
        refine (norm_sub_le _ _).trans ((add_le_add hSmoothed hCentered').trans_eq ?_)
        unfold α β
        field_simp [hC.ne',hP.ne',hK.ne']
        ring
      have hTr (a : ℂ) : (Tᴴ*(a • (1:M[k+1]))).trace = 0 := by
        rw [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_conjTranspose,hT,star_zero,smul_zero]
      have hPair : crossoverSourcePositiveMixedPairing T u = (Tᴴ*Z₀).trace := by
        unfold crossoverSourcePositiveMixedPairing ginibreSchurFramePairing Z₀ Z
        simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub,Matrix.mul_one,
          Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_assoc,hTr,sub_zero,add_zero,smul_smul]
        rfl
      have hBound : |(c n*crossoverSourcePositiveMixedPairing T u).re| ≤ K*‖Z₀‖ := by
        rw [hPair,← smul_eq_mul,← Matrix.trace_smul,← Matrix.smul_mul]
        refine (norm_trace_le_card_mul_l2_opNorm _).trans ?_
        have hA' : ‖(c n) • Tᴴ‖ ≤ A*‖T‖ := by
          rw [norm_smul,Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right hCoeffN (norm_nonneg _)
        calc
          _ ≤ (k+1:ℝ)*((A*‖T‖)*‖Z₀‖) := mul_le_mul_of_nonneg_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))) (by positivity)
          _ ≤ _ := by
            rw [← mul_assoc,← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      have hFinal : |(c n*crossoverSourcePositiveMixedPairing T u).re| ≤ ε :=
        hBound.trans ((mul_le_mul_of_nonneg_left hZ hK.le).trans_eq (by field_simp))
      exact (not_lt_of_ge hFinal) hu
    _ ≤ (μ n).real E+(μ n).real F+(μ n).real G :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ < p := by
      change (μ n).real E ≤ p/4 at hTubeN
      change (μ n).real F ≤ p/4 at hCrossN
      change (μ n).real G ≤ p/4 at hCubicN
      linarith only [hTubeN,hCrossN,hCubicN,hp]

end NHBandPoisson
