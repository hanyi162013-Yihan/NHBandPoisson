module

public import NHBandPoisson.CrossoverPositiveDefectWidthShift

/-! The closed positive defect-sector suppression survives fixed
exponential insertions of the failed-site costs. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3200000 in
theorem exists_crossoverPositiveDefectSector_relative_bounds_with_siteCost (k : ℕ)
    {δ H ε C : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 0 < H) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ p : ℕ, ∃ r A B P b : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧ 1 ≤ P ∧ 0 < b ∧
      (∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
        ∀ j, |ginibreHermitianTangentComponent x j| ≤ ε) ∧
      ∀ᶠ W : ℕ in atTop, ∀ (n : ℕ), 3 ≤ n+1 → ((n+1:ℕ):ℝ)/W ≤ H →
        ∀ {q : ℝ}, 0 ≤ q → q ≤ 1-δ → ∀ (D : Finset (Fin (n+1))),
          let X := HermitianMatrixCoordinates (k+1)
          let d := Fintype.card (GinibreHermitianComponent (k+1))
          let Z := ginibreFrameTangentFreePartition (k+1) n q ((W+p:ℕ):ℝ)
          let E (y : Fin n → X) := ENNReal.ofReal (Real.exp
            (C * ∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i)))
          (∫⁻ y : Fin n → X, ({y | crossoverPositiveDefectSet r y = D} : Set (Fin n → X)).indicator
            (fun y => E y * crossoverPositiveClosedHaarWeight ((W+p:ℕ):ℝ) q y) y) ≤
          ENNReal.ofReal (A*(W:ℝ)^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card) * Z := by
  obtain ⟨r,A₀,B,P,b,hr,hA₀,hB,hP,hb,hChart,hSector⟩ :=
    exists_crossoverPositiveDefectSector_relative_bounds k hδ hδ₁ hH hε
  obtain ⟨p,hp⟩ := exists_nat_gt (2*C/δ)
  have hp' : C ≤ (p:ℝ)*(δ/2) := by
    have h := (div_lt_iff₀ hδ).mp hp
    linarith only [h]
  let K := Real.exp ((p:ℝ)*((k+1:ℝ)^2/2)*H)
  refine ⟨p,r,A₀*K,B,P,b,hr,mul_pos hA₀ (Real.exp_pos _),hB,hP,hb,hChart,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hSector,eventually_ge_atTop 1] with W hW hW₁
  intro n hL hAspect q hq hBulk D X d Z E
  let S : Set (Fin n → X) := {y | crossoverPositiveDefectSet r y = D}
  let Z₀ := ginibreFrameTangentFreePartition (k+1) n q W
  have hWpos : 0 < W := Nat.succ_le_iff.mp hW₁
  have hRatio : (n:ℝ)/W ≤ H := (div_le_div_of_nonneg_right (by push_cast; linarith)
    (Nat.cast_nonneg _)).trans hAspect
  have hZ : Z₀ ≤ ENNReal.ofReal K * Z := by
    refine (ginibreFrameTangentFreePartition_le_add_width (k+1) n W p hq hδ hδ₁ hBulk hWpos).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hRatio (by positivity)
  have hI : (∫⁻ y, S.indicator (fun y => E y * crossoverPositiveClosedHaarWeight ((W+p:ℕ):ℝ) q y) y) ≤
      ∫⁻ y, S.indicator (crossoverPositiveClosedHaarWeight (W:ℝ) q) y := by
    apply lintegral_mono
    intro y
    by_cases h : y ∈ S
    · rw [indicator_of_mem h,indicator_of_mem h]
      simpa only [E,Nat.cast_add] using crossoverPositiveClosedHaarWeight_mul_siteCost_le_shift
        y D hq hδ.le hBulk hC hp' (Nat.cast_nonneg p)
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  refine hI.trans ((hW n hL hAspect hq hBulk D).trans ?_)
  refine (mul_le_mul' le_rfl hZ).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end NHBandPoisson
