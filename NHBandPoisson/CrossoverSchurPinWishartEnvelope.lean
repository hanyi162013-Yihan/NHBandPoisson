module

public import NHBandPoisson.CrossoverSchurPinRadialTrace

/-! The local radial envelope has bounded exponential moments for the
actual product Wishart law at bounded aspect ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal

namespace NHBandPoisson

variable {k : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverSchurPinWishartTube : Set (J → M) := {R | ∀ i, ‖R i-1‖≤1}

set_option maxHeartbeats 1000000 in
theorem measurableSet_crossoverSchurPinWishartTube :
    MeasurableSet (crossoverSchurPinWishartTube (k:=k) (J:=J)) := by
  change MeasurableSet {R : J → M | ∀ i, ‖R i-1‖≤1}
  simp_rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun R : J → M ↦ R i) := measurable_pi_apply i
  have h : Measurable (fun R : J → M ↦ R i-(1:M)) := hm.sub measurable_const
  exact measurableSet_le h.norm measurable_const

theorem exists_crossoverSchurPinWishartEnvelope (hk : 0<k) (D : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ {J : Type*} [Fintype J] {W : ℕ}, 0<W → 4*(k:ℝ)≤(W:ℝ)/2 →
      2*(k:ℝ)^4≤(W:ℝ)/128 → (Fintype.card J:ℝ)/(W:ℝ) ≤ D →
      let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)
      let t (R : J → M) := (k:ℝ)^2+2*k*ginibreWishartFieldCenteredTrace R+(k:ℝ)^2*ginibreWishartFieldClippedOperatorEnergy R
      (∫⁻ R, ENNReal.ofReal (Real.exp (t R)) ∂μ) ≤ ENNReal.ofReal K := by
  obtain ⟨C,hC,hMom⟩ := exists_lintegral_exp_ginibreWishartOperatorEnergy_le hk
  let T := 2*(k:ℝ)*(4*k)^2
  let V := C*(2*(k:ℝ)^2)
  let c := Real.exp ((k:ℝ)^2)
  refine ⟨c*(Real.exp (T*D)+Real.exp (V*D)),by dsimp only [c]; positivity,?_⟩
  intro J _ W hW hTr hQuad hRatio μ t
  let f (R : J → M) := ENNReal.ofReal (Real.exp ((4*(k:ℝ))*ginibreWishartFieldCenteredTrace R))
  let g (R : J → M) := ENNReal.ofReal (Real.exp ((2*(k:ℝ)^2)*ginibreWishartFieldClippedOperatorEnergy R))
  have hf : Measurable f := (Real.measurable_exp.comp (measurable_ginibreWishartFieldCenteredTrace.const_mul _)).ennreal_ofReal
  have h₁ := lintegral_exp_ginibreWishartFieldCenteredTrace_le (J:=J) hk hW (a:=4*(k:ℝ))
    (by rwa [abs_of_nonneg (by positivity)])
  have h₂ := hMom (J:=J) hW (a:=2*(k:ℝ)^2) (by positivity) (by nlinarith only [hQuad])
  have hb (R : J → M) : ENNReal.ofReal (Real.exp (t R)) ≤ ENNReal.ofReal c*(f R+g R) := by
    let a := 2*(k:ℝ)*ginibreWishartFieldCenteredTrace R
    let b := (k:ℝ)^2*ginibreWishartFieldClippedOperatorEnergy R
    have he : Real.exp (a+b)≤Real.exp (2*a)+Real.exp (2*b) := by
      rcases le_total a b with hh|hh
      · exact (Real.exp_le_exp.mpr (by linarith : a+b≤2*b)).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
      · exact (Real.exp_le_exp.mpr (by linarith : a+b≤2*a)).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    change ENNReal.ofReal (Real.exp ((k:ℝ)^2+a+b)) ≤ _
    rw [add_assoc,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply mul_le_mul' le_rfl
    dsimp only [f,g]
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact he.trans_eq (by dsimp only [a,b]; congr 2 <;> ring)
  have hT : 0≤T := by dsimp [T]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  calc
    _ ≤ ∫⁻ R, ENNReal.ofReal c*(f R+g R) ∂μ := lintegral_mono hb
    _ = ENNReal.ofReal c*((∫⁻ R, f R ∂μ)+(∫⁻ R, g R ∂μ)) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hf]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _),ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      apply mul_le_mul' le_rfl
      exact add_le_add (h₁.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRatio hT))))
        (h₂.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRatio hV))))

end NHBandPoisson
