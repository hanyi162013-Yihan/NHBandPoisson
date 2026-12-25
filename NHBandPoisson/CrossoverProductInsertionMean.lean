module

public import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute mean convergence of bounded source insertions on the
compact and positive marginals passes to their joint product. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem tendsto_integral_norm_crossoverProductInsertion_sub_zero
    {R U X : ℕ→Type*} [∀ n,MeasurableSpace (R n)]
    [∀ n,MeasurableSpace (U n)] [∀ n,MeasurableSpace (X n)]
    (μ : ∀ n,Measure (R n)) (ν : ∀ n,Measure (U n)) (κ : ∀ n,Measure (X n))
    [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    {M N K : ℝ≥0∞} (hM : M≠⊤) (hN : N≠⊤) (hK : K≠⊤)
    (hMass : ∀ᶠ n in atTop,μ n univ≤M ∧ ν n univ≤N ∧ κ n univ≤K)
    (F F₀ : ∀ n,U n→ℂ) (G G₀ : ∀ n,X n→ℂ)
    (hF : ∀ n,Measurable (F n)) (hF₀ : ∀ n,Measurable (F₀ n))
    (hG : ∀ n,Measurable (G n)) (hG₀ : ∀ n,Measurable (G₀ n))
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hFB : ∀ n u,‖F n u‖≤A ∧ ‖F₀ n u‖≤A)
    (hGB : ∀ n x,‖G n x‖≤B ∧ ‖G₀ n x‖≤B)
    (hFL1 : Tendsto (fun n ↦ ∫ u,‖F n u-F₀ n u‖ ∂ν n) atTop (𝓝 0))
    (hGL1 : Tendsto (fun n ↦ ∫ x,‖G n x-G₀ n x‖ ∂κ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z,‖F n z.2.1*G n z.2.2-F₀ n z.2.1*G₀ n z.2.2‖
      ∂(μ n).prod ((ν n).prod (κ n))) atTop (𝓝 0) := by
  let P n := (μ n).prod ((ν n).prod (κ n))
  let left n (u : U n) := ‖F n u-F₀ n u‖
  let right n (x : X n) := ‖G n x-G₀ n x‖
  let E n (z : R n×(U n×X n)) := ‖F n z.2.1*G n z.2.2-F₀ n z.2.1*G₀ n z.2.2‖
  have hFB' n u : left n u≤2*A :=
    (norm_sub_le _ _).trans ((add_le_add (hFB n u).1 (hFB n u).2).trans_eq (two_mul A).symm)
  have hGB' n x : right n x≤2*B :=
    (norm_sub_le _ _).trans ((add_le_add (hGB n x).1 (hGB n x).2).trans_eq (two_mul B).symm)
  have hPoint n (z : R n×(U n×X n)) :
      E n z≤left n z.2.1*B+A*right n z.2.2 := by
    have he : F n z.2.1*G n z.2.2-F₀ n z.2.1*G₀ n z.2.2=
        (F n z.2.1-F₀ n z.2.1)*G n z.2.2+F₀ n z.2.1*(G n z.2.2-G₀ n z.2.2) := by ring
    unfold E
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hGB n z.2.2).1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hFB n z.2.1).2 (norm_nonneg _))
  have hLim := (hFL1.mul_const (M.toReal*B*K.toReal)).add (hGL1.mul_const (M.toReal*A*N.toReal))
  simp only [zero_mul,zero_add] at hLim
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_ hLim
  filter_upwards [hMass] with n hn
  let : IsFiniteMeasure (μ n) := ⟨hn.1.trans_lt hM.lt_top⟩
  let : IsFiniteMeasure (ν n) := ⟨hn.2.1.trans_lt hN.lt_top⟩
  let : IsFiniteMeasure (κ n) := ⟨hn.2.2.trans_lt hK.lt_top⟩
  have hAₙ : (μ n).real univ≤M.toReal := ENNReal.toReal_mono hM hn.1
  have hBₙ : (ν n).real univ≤N.toReal := ENNReal.toReal_mono hN hn.2.1
  have hCₙ : (κ n).real univ≤K.toReal := ENNReal.toReal_mono hK hn.2.2
  have hLeft : Measurable (left n) := ((hF n).sub (hF₀ n)).norm
  have hRight : Measurable (right n) := ((hG n).sub (hG₀ n)).norm
  have hM₀ : Measurable (fun z : R n×(U n×X n) ↦ left n z.2.1*B) :=
    (hLeft.comp (measurable_fst.comp measurable_snd)).mul_const B
  have hM₁ : Measurable (fun z : R n×(U n×X n) ↦ A*right n z.2.2) :=
    (hRight.comp (measurable_snd.comp measurable_snd)).const_mul A
  have hI₀ : Integrable (fun z : R n×(U n×X n) ↦ left n z.2.1*B) (P n) :=
    (integrable_const (2*A*B)).mono' hM₀.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hB)]
      exact mul_le_mul_of_nonneg_right (hFB' n z.2.1) hB)
  have hI₁ : Integrable (fun z : R n×(U n×X n) ↦ A*right n z.2.2) (P n) :=
    (integrable_const (A*(2*B))).mono' hM₁.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hA (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hGB' n z.2.2) hA)
  have hEM : Measurable (E n) := by
    unfold E
    exact ((((hF n).comp (measurable_fst.comp measurable_snd)).mul
      ((hG n).comp (measurable_snd.comp measurable_snd))).sub
      (((hF₀ n).comp (measurable_fst.comp measurable_snd)).mul
        ((hG₀ n).comp (measurable_snd.comp measurable_snd)))).norm
  have hIE : Integrable (E n) (P n) := (hI₀.add hI₁).mono' hEM.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPoint n z)
  refine (integral_mono hIE (hI₀.add hI₁) (hPoint n)).trans ?_
  have hFold₀ : (∫ z : R n×(U n×X n),left n z.2.1*B ∂P n)=
      (μ n).real univ*((∫ u,left n u ∂ν n)*((κ n).real univ*B)) := by
    have hO := integral_prod_mul (μ:=μ n) (ν:=(ν n).prod (κ n)) (fun _ ↦ (1:ℝ))
      (fun z ↦ left n z.1*B)
    have hIn := integral_prod_mul (μ:=ν n) (ν:=κ n) (left n) (fun _ ↦ B)
    rw [integral_const,smul_eq_mul] at hIn
    simpa only [P,one_mul,integral_const,smul_eq_mul,mul_one,hIn] using hO
  have hFold₁ : (∫ z : R n×(U n×X n),A*right n z.2.2 ∂P n)=
      (μ n).real univ*((ν n).real univ*A)*(∫ x,right n x ∂κ n) := by
    have hO := integral_prod_mul (μ:=μ n) (ν:=(ν n).prod (κ n)) (fun _ ↦ (1:ℝ))
      (fun z ↦ A*right n z.2)
    have hIn := integral_prod_mul (μ:=ν n) (ν:=κ n) (fun _ ↦ A) (right n)
    rw [integral_const,smul_eq_mul] at hIn
    simpa only [P,one_mul,integral_const,smul_eq_mul,mul_one,hIn,mul_assoc] using hO
  change (∫ z,left n z.2.1*B+A*right n z.2.2 ∂P n)≤_
  rw [integral_add hI₀ hI₁,hFold₀,hFold₁]
  have hL₀ : 0≤∫ u,left n u ∂ν n := integral_nonneg fun _ ↦ norm_nonneg _
  have hR₀ : 0≤∫ x,right n x ∂κ n := integral_nonneg fun _ ↦ norm_nonneg _
  refine add_le_add ?_ ?_
  · calc
      _ ≤ M.toReal*((∫ u,left n u ∂ν n)*(K.toReal*B)) := by
        gcongr
      _ = _ := by unfold left; ring
  · calc
      _ ≤ M.toReal*(N.toReal*A)*(∫ x,right n x ∂κ n) := by
        gcongr
      _ = _ := by unfold right; ring

end NHBandPoisson
