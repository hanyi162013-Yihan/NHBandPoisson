module

public import NHBandPoisson.CrossoverArcCompanionEnvelopeMoments
public import NHBandPoisson.CrossoverArcPhysicalWindingMeasurable

/-! Regular-chart moments for the normalized companion with arbitrary jointly
sampled angular increments and radial means. Only the free amplitude marginal
enters the estimate. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem measurable_crossoverArcCompanionGradeEnvelope {l : ℕ} (d : ℕ) (κ : ℝ) :
    Measurable (crossoverArcCompanionGradeEnvelope (l:=l) d κ) :=
  Finset.measurable_fun_sum _ fun p _ ↦
    (((((measurable_ginibreScalarDiagonalIntervalSupport 1).const_mul 3).add
      (measurable_ginibreScalarDiagonalIntervalSupport p)).exp).const_mul _)

theorem exists_integral_pow_crossoverArcCenteredCompanionReadout_regular_le
    (T K : ℝ) (n : ℕ) :
    ∃ η M : ℝ, 0<η ∧ 0<M ∧ ∀ l : ℕ, 3≤l+1 →
      ∀ {W B : ℝ}, 0<W → (l+1:ℝ)/W≤T → 0≤B →
      ∀ (a g : Fin (l+1)→ℂ) (w : ℂ), (l+1:ℝ)*(‖w‖+4*B)≤K →
      (∀ i, ‖g i‖≤1) → (∀ i, ‖a i‖≤B) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        (ξ : Ω→Fin l→ℝ) (b y : Ω→Fin (l+1)→ℝ) (R : Ω→Fin (l+1)→ℂ),
      Measurable ξ → μ.map ξ=ginibreScalarTangentFreeLaw l 0 W →
      Measurable b → Measurable y → Measurable R →
      (∀ z,b z=Fin.snoc (α:=fun _ ↦ ℝ) (ξ z) (-∑ i,ξ z i)) →
      ∀ S : Set Ω, MeasurableSet S →
      (∀ z∈S,∀ i, |b z i|≤η ∧ |y z i|≤η ∧ ‖R z i-1‖≤η) →
      let F := S.indicator (fun z ↦ crossoverArcCenteredCompanionReadout (b z) (y z) a g w (R z))
      Integrable (fun z ↦ ‖F z‖^n) μ ∧ (∫ z, ‖F z‖^n ∂μ)≤M := by
  obtain ⟨η,A,C,hη,hA,hC,hDet⟩ := exists_norm_crossoverArcCenteredCompanionReadout_le_gradeEnvelope
  obtain ⟨M,hM,hMom⟩ := exists_integral_pow_crossoverArcCompanionGradeEnvelope_le T (C*K) n
  refine ⟨η,A^n*M,hη,by positivity,?_⟩
  intro l hl W B hW hTime hB a g w hBudget hg ha Ω _ μ ξ b y R hξ hLaw hb hy hR hpin S hS hreg F
  let κ := C*((l+1:ℕ):ℝ)*(‖w‖+4*B)
  let d := 2*(l+1)+2
  let E := crossoverArcCompanionGradeEnvelope (l:=l) d κ
  have hκ : 0≤κ := by unfold κ; positivity
  have hκ' : κ≤C*K := by simpa [κ,Nat.cast_add,Nat.cast_one,mul_assoc] using mul_le_mul_of_nonneg_left hBudget hC.le
  obtain ⟨hI,hBound⟩ := hMom l d hW hTime hκ hκ'
  have hE : Measurable E := measurable_crossoverArcCompanionGradeEnvelope d κ
  have hm := hE.pow_const n
  have hi : Integrable (fun z ↦ E (ξ z)^n) μ :=
    (integrable_map_measure hm.aestronglyMeasurable hξ.aemeasurable).mp (hLaw ▸ hI)
  have he (x) : 0≤E x := Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hj := Complex.continuous_ofReal.measurable.comp
    ((continuous_crossoverRankOnePhysicalReciprocalJacobian (l:=l)).measurable.comp hb)
  have hD := continuous_id.matrix_det.measurable.comp (measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy hR)
  have hN := continuous_id.matrix_det.measurable.comp (measurable_crossoverArcCenteredCompanionMatrix hl a g w hb hy hR)
  have hF : Measurable F := ((hj.mul (hN.div hD)).div_const _).indicator hS
  have hpt (z) : ‖F z‖^n≤A^n*E (ξ z)^n := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases hz : z∈S
    · have h := hDet l hl (ξ z) (y z) a g (R z) w (B:=B)
      rw [← hpin z] at h
      simpa [F,E,d,κ,Set.indicator_of_mem hz] using h (hreg z hz) hg ha
    · simpa [F,Set.indicator_of_notMem hz] using mul_nonneg hA.le (he (ξ z))
  have hiF := (hi.const_mul (A^n)).mono' (hF.norm.pow_const n).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hpt z)
  refine ⟨hiF,(integral_mono hiF (hi.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA.le _)
  calc
    _ = ∫ x,E x^n ∂(μ.map ξ) := (integral_map hξ.aemeasurable hm.aestronglyMeasurable).symm
    _ ≤ _ := hLaw ▸ hBound

end NHBandPoisson
