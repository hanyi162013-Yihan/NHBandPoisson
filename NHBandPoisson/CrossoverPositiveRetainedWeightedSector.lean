module

public import NHBandPoisson.CrossoverPositiveDefectMarkedRelativeMass
public import NHBandPoisson.CrossoverPositiveDefectCombinedMoment
public import NHBandPoisson.CrossoverPositiveDefectWidthShift

/-! Retained transfer moments and failed-site action costs can be paid
in the same positive defect-sector estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 3900000 in
theorem exists_crossoverPositiveRetainedWeightedSector_relative_bounds (k : ℕ)
    {δ H : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 0 < H) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {p s u : ℝ}, 0 ≤ p → 0 ≤ s → 0 ≤ u →
      ∀ {ε C : ℝ}, 0 < ε → 0 ≤ C →
      ∃ b₀ : ℕ, ∃ r A B P b : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧ 1 ≤ P ∧ 0 < b ∧
      (∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
        ∀ j, |ginibreHermitianTangentComponent x j| ≤ ε) ∧
      ∀ᶠ W : ℕ in atTop, ∀ (n : ℕ), 3 ≤ n+1 → ((n+1:ℕ):ℝ)/W ≤ H →
        ∀ {q : ℝ}, 0 ≤ q → q ≤ 1-δ → ∀ (D : Finset (Fin (n+1))),
          let X := HermitianMatrixCoordinates (k+1)
          let d := Fintype.card (GinibreHermitianComponent (k+1))
          let E := insert (Fin.last n) D
          let Z := ginibreFrameTangentFreePartition (k+1) n q ((W+b₀:ℕ):ℝ)
          let F (y : Fin n → X) := ENNReal.ofReal (Real.exp
            (C*∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i)))
          let M := crossoverPositiveRetainedTransferMark E.card τ p s u
          (∫⁻ y : Fin n → X, ({y | crossoverPositiveDefectSet r y = D} : Set (Fin n → X)).indicator
            (fun y => (F y*crossoverPositiveClosedHaarWeight ((W+b₀:ℕ):ℝ) q y) *
              M (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E)) y) ≤
          ENNReal.ofReal (A*(W:ℝ)^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card) * Z := by
  obtain ⟨c,hc,hc₁,HS⟩ := exists_crossoverPositiveDefectSector_marked_relative_bounds k hδ hδ₁ hH
  obtain ⟨τ,hτ,HT⟩ := exists_crossoverPositiveRetainedTransferMark_fourth_le k hδ hδ₁ hc hc₁ hH.le
  refine ⟨τ,hτ,?_⟩
  intro p s u hp hs hu ε C hε hC
  obtain ⟨r,A₀,B,P₀,b,hr,hA₀,hB,hP₀,hb,hChart,hSector⟩ := HS hε
  obtain ⟨T,hT,L,W₀,hL,hW₀,hMark⟩ := HT hp hs hu
  obtain ⟨b₀,hb₀⟩ := exists_nat_gt (2*C/δ)
  have hb₀' : C ≤ (b₀:ℝ)*(δ/2) := by
    have h := (div_lt_iff₀ hδ).mp hb₀
    linarith only [h]
  let T₀ := max 1 T
  have hT₀ : T₀ ≠ ⊤ := (max_lt (by simp) (lt_top_iff_ne_top.mpr hT)).ne
  have hT₁ : 1 ≤ T₀ := le_max_left _ _
  have hTpos : 0 < T₀.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hT₁)) hT₀
  let K := Real.exp ((b₀:ℝ)*((k+1:ℝ)^2/2)*H)
  let A := T₀.toReal*Real.exp L*A₀*K
  let P := P₀*Real.exp L
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hP₀ (Real.one_le_exp_iff.mpr hL)
  refine ⟨b₀,r,A,B,P,b,hr,by unfold A; positivity,hB,hP,hb,hChart,?_⟩
  have hWide := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max W₀ (1:ℝ)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hSector,hWide] with W hW hWidth
  intro n hn hAspect q hq hBulk D X d E Z F M
  let S : Set (Fin n → X) := {y | crossoverPositiveDefectSet r y = D}
  let Z₀ := ginibreFrameTangentFreePartition (k+1) n q W
  let m (y : Fin n → X) :=
    M (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E)
  have hWpos : 0 < W := by
    exact_mod_cast (zero_lt_one.trans_le ((le_max_right W₀ 1).trans hWidth))
  have hRatio : (n:ℝ)/W ≤ H := (div_le_div_of_nonneg_right (by push_cast; linarith)
    (Nat.cast_nonneg _)).trans hAspect
  have hZ : Z₀ ≤ ENNReal.ofReal K*Z := by
    refine (ginibreFrameTangentFreePartition_le_add_width (k+1) n W b₀ hq hδ hδ₁ hBulk hWpos).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hRatio (by positivity)
  have hI : (∫⁻ y, S.indicator (fun y => (F y*crossoverPositiveClosedHaarWeight ((W+b₀:ℕ):ℝ) q y)*
      m y) y) ≤ ∫⁻ y, S.indicator (fun y => crossoverPositiveClosedHaarWeight (W:ℝ) q y*m y) y := by
    apply lintegral_mono
    intro y
    by_cases h : y ∈ S
    · rw [indicator_of_mem h,indicator_of_mem h]
      apply mul_le_mul' _ le_rfl
      simpa only [F,Nat.cast_add] using crossoverPositiveClosedHaarWeight_mul_siteCost_le_shift
        y D hq hδ.le hBulk hC hb₀' (Nat.cast_nonneg b₀)
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  let Q := T₀*ENNReal.ofReal (Real.exp (L*((D.card:ℝ)+1)))
  have hE : E.card ≤ D.card+1 := Finset.card_insert_le _ _
  have hQ : T*ENNReal.ofReal (Real.exp (L*E.card)) ≤ Q := by
    refine mul_le_mul' (le_max_right _ _) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hE) hL
  have hQ₁ : 1 ≤ Q := by
    refine one_le_mul_of_one_le_of_one_le hT₁ ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  have hQ' : Q^(1/4:ℝ) ≤ Q :=
    (ENNReal.rpow_le_rpow_of_exponent_le hQ₁ (show (1/4:ℝ) ≤ 1 by norm_num)).trans_eq (ENNReal.rpow_one _)
  have hμ := hMark hq hBulk ((le_max_left _ _).trans hWidth) (by simpa only [Nat.cast_succ] using hAspect) E
  have hm := hW n hn hAspect hq hBulk D M
    (measurable_crossoverPositiveRetainedTransferMark _ _ _ _ _) Q (hμ.trans hQ)
  refine hI.trans (hm.trans ?_)
  refine (mul_le_mul' (mul_le_mul' hQ' le_rfl) hZ).trans_eq ?_
  unfold Q
  rw [← ENNReal.ofReal_toReal hT₀,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold A P
  rw [mul_pow,show L*((D.card:ℝ)+1)=L+(D.card:ℝ)*L by ring,Real.exp_add,
    Real.exp_nat_mul]
  ring

end NHBandPoisson
