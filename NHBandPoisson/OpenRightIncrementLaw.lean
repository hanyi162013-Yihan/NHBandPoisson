module

public import NHBandPoisson.OpenRightProfileLaw
public import NHBandPoisson.PathScoreRegularityTail

/-! The exact ordinary open-path right intensity in the free increments
and the comparison step for its irregular-profile bound. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem measurable_pathLogMassIncrements {n : ℕ} :
    Measurable (pathLogMassIncrements (n:=n)) :=
  measurable_pi_iff.mpr fun j ↦ (Real.measurable_log.comp (measurable_pi_apply j.succ)).sub
    (Real.measurable_log.comp (measurable_pi_apply j.castSucc))

noncomputable def openRightUnmarkedIncrementWeight (k n : ℕ) (z : ℂ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  openRightUnmarkedLogWeight k n z (openPathCumulativeLog y)

theorem measurable_openRightUnmarkedIncrementWeight (k n : ℕ) :
    Measurable (fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedIncrementWeight k n p.1 p.2) :=
  (measurable_openRightUnmarkedLogWeight k n).comp
    (measurable_fst.prodMk ((measurePreserving_openPathCumulativeLog n).measurable.comp measurable_snd))

set_option maxHeartbeats 1500000 in
theorem lintegral_open_pinnedRight_incrementProfile (k n : ℕ)
    {F : ℂ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let i : Site (k+1) (n+1) := (0,0)
    (∫⁻ A, ∑ j : Fin (Fintype.card (Site (k+1) (n+1))),
      F (orderedEigenvalues A j,pathLogMassIncrements (blockMass (pinnedVector i
        (pinnedCoordinates i (indexedRightEigenpair j A))))) ∂openMatrixLaw (k+1) (n+1)) =
      pinnedChartMassConstantWidth k n * ∫⁻ z, ∫⁻ y, openRightUnmarkedIncrementWeight k n z y*F (z,y) := by
  let T (q : ℂ × (Fin n → ℝ)) := (q.1,pathLogMassIncrements (pinnedProfileMass q.2))
  have hT : Measurable T := measurable_fst.prodMk
    (measurable_pathLogMassIncrements.comp (continuous_pinnedProfileMass.measurable.comp measurable_snd))
  let K := F ∘ T
  have hK : Measurable K := hF.comp hT
  have h := lintegral_open_pinnedRight_logProfile k n hK
  let i : Site (k+1) (n+1) := (0,0)
  let x (A : BandMatrix (k+1) (n+1)) (j : Fin (Fintype.card (Site (k+1) (n+1)))) :=
    pinnedVector i (pinnedCoordinates i (indexedRightEigenpair j A))
  let Z (A : BandMatrix (k+1) (n+1)) (j : Fin (Fintype.card (Site (k+1) (n+1)))) :=
    orderedEigenvalues A j
  change (∫⁻ A, ∑ j, F (Z A j,pathLogMassIncrements (blockMass (x A j))) ∂openMatrixLaw (k+1) (n+1))=_
  have hL (A : BandMatrix (k+1) (n+1)) :
      (∑ j, F (Z A j,pathLogMassIncrements (blockMass (x A j))))=
        ∑ j, K (Z A j,logMassProfile (x A j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun y ↦ F (Z A j,y)) pathLogMassIncrements_eq_chart
  rw [lintegral_congr hL]
  refine h.trans (congrArg (fun x : ℝ≥0∞ ↦ pinnedChartMassConstantWidth k n*x) ?_)
  apply lintegral_congr
  intro z
  let G (x : Fin n → ℝ) := openRightUnmarkedLogWeight k n z x*K (z,x)
  have hG : Measurable G := by
    change Measurable (((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedLogWeight k n p.1 p.2)*K) ∘
      (fun x : Fin n → ℝ ↦ (z,x)))
    exact ((measurable_openRightUnmarkedLogWeight k n).mul hK).comp (measurable_const.prodMk measurable_id)
  change (∫⁻ x, G x)=_
  rw [← (measurePreserving_openPathCumulativeLog n).lintegral_comp hG]
  apply lintegral_congr
  intro y
  change openRightUnmarkedLogWeight k n z (openPathCumulativeLog y)*
    F (z,pathLogMassIncrements (pinnedProfileMass (openPathCumulativeLog y)))=
      openRightUnmarkedIncrementWeight k n z y*F (z,y)
  simp only [pathLogMassIncrements_pinnedProfileMass,openRightUnmarkedIncrementWeight]

set_option maxHeartbeats 1500000 in
theorem exists_openRightUnmarkedWeight_irregularTail_le {δ L : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hL : 0≤L) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0<c ∧ 0<η ∧ 0<W₀ ∧
      ∀ k n, 2*d+2≤n → W₀≤((k+1:ℕ):ℝ) → ∀ z∈bulk δ,
      ∀ H : (Fin n → ℝ) → ℝ, Measurable H →
      (∀ i x a, H x-H (openPathCoordinateShift x i a)≤L*|a|) →
      ∀ A B : ℝ≥0∞,
      (∀ y, openRightUnmarkedIncrementWeight k n z y≤
        A*openPathGibbsWeight (fun _ ↦ ‖z‖^2) (k+1:ℕ) H y) →
      (∀ y, openPathGibbsWeight (fun _ ↦ ‖z‖^2) (k+1:ℕ) H y≤
        B*openRightUnmarkedIncrementWeight k n z y) →
      (∫⁻ y in {y | ¬OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c y}, openRightUnmarkedIncrementWeight k n z y)≤
        (A*B*(n*ENNReal.ofReal (2*Real.exp (-η*(k+1:ℕ)))))*(∫⁻ y, openRightUnmarkedIncrementWeight k n z y) := by
  obtain ⟨d,c,η,W₀,hc,hη,hW₀,hTail⟩ := exists_openPathGibbs_irregularTail_le hδ hδ' hL
  refine ⟨d,c,η,W₀,hc,hη,hW₀,?_⟩
  intro k n hn hW z hz H hH hLip A B hA hB
  let q : Fin (n+1) → ℝ := fun _ ↦ ‖z‖^2
  let S := {y | ¬OpenPathScoreRegular q c y}
  let T := n*ENNReal.ofReal (2*Real.exp (-η*(k+1:ℕ)))
  let V := openPathGibbsWeight q (k+1:ℕ) H
  let U := openRightUnmarkedIncrementWeight k n z
  have hU : Measurable U := by
    change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedIncrementWeight k n p.1 p.2) ∘
      (fun y : Fin n → ℝ ↦ (z,y)))
    exact (measurable_openRightUnmarkedIncrementWeight k n).comp (measurable_const.prodMk measurable_id)
  have hV : Measurable V := measurable_openPathGibbsWeight q _ hH
  have hz' : ‖z‖^2≤1-δ := hz
  have h := hTail n hn q (‖z‖^2) (sq_nonneg _) hz' (fun _ ↦ ⟨sq_nonneg _,hz'⟩)
    (fun _ _ ↦ rfl) (k+1:ℕ) hW volume H hH hLip
  have hCompare : (∫⁻ y, V y)≤B*(∫⁻ y, U y) := by
    rw [← lintegral_const_mul _ hU]
    exact lintegral_mono hB
  change (∫⁻ y in S,U y)≤A*B*T*(∫⁻ y,U y)
  calc
    _ ≤ ∫⁻ y in S, A*V y := lintegral_mono hA
    _ = A*(∫⁻ y in S,V y) := lintegral_const_mul _ hV
    _ ≤ A*(T*(∫⁻ y,V y)) := mul_le_mul_of_nonneg_left h zero_le
    _ ≤ A*(T*(B*(∫⁻ y,U y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCompare zero_le) zero_le
    _ = _ := by ac_rfl

end NHBandPoisson
