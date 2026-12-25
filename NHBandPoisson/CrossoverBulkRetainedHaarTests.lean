module

public import NHBandPoisson.CrossoverBulkScalarAnchorTransport
public import NHBandPoisson.CrossoverIntegratedSectionLimit

/-! Fixed-anchor limits with a common tilted reference can be
integrated over the initial unitary with absolute domination. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "E[" l "," Ω "]" => (J[l]→M)×(Ω×(Fin l→X))

set_option maxHeartbeats 2400000 in
theorem measurable_crossoverBulkRetainedScalar_joint_anchor
    {Ω : Type*} [MeasurableSpace Ω] (a : ℂ) (Z : Ω→V[l]) (hZ : Measurable Z) (b : ℝ)
    (hCut : MeasurableSet (crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ (1:G)) Z b)) :
    let A (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ u) Z b
    let S (u : G) (p : E[l,Ω]) := crossoverBulkNormalizedScalarFactor a (ginibreFrameCloseCoordinates p.2.2)
      u (Z p.2.1) p.1
    Measurable (fun z : G×E[l,Ω] ↦ (A z.1).indicator (S z.1) z.2) := by
  intro A S
  let C : Set (G×E[l,Ω]) := Prod.snd ⁻¹' A 1
  have hC : MeasurableSet C := measurable_snd hCut
  have hS : Measurable (fun z : G×E[l,Ω] ↦ S z.1 z.2) := measurable_crossoverBulkNormalizedScalarFactor_comp
    a (measurable_ginibreFrameCloseCoordinates.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    measurable_fst (hZ.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    (measurable_fst.comp measurable_snd)
  have hA (u : G) : A u=A 1 := crossoverBulkRetainedNormalizedChart_anchor_eq _ _ _ _
  have heq : (fun z : G×E[l,Ω] ↦ (A z.1).indicator (S z.1) z.2)=C.indicator (fun z ↦ S z.1 z.2) := by
    funext z
    rw [hA z.1]
    by_cases hz : z∈C
    · rw [indicator_of_mem hz,indicator_of_mem (show z.2∈A 1 from hz)]
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z.2∉A 1 from hz)]
  rw [heq]
  exact hS.indicator hC

set_option maxHeartbeats 6600000 in
theorem tendsto_crossoverBulkRetainedHaar_of_section_limits
    (l W : ℕ→ℕ) (a : ℕ→ℂ)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (η : ∀ n,Measure (Ω n×(Fin (l n)→X)))
    [∀ n,SFinite (η n)]
    (p : ∀ n,(Ω n×(Fin (l n)→X))→ℝ≥0∞) (hp : ∀ n,Measurable (p n))
    (Z : ∀ n,Ω n→V[l n]) (hZ : ∀ n,Measurable (Z n)) (b : ℕ→ℝ)
    (F₀ : ∀ n,G×E[l n,Ω n]→ℂ) (hF : ∀ n,Measurable (F₀ n))
    {B : ℝ} (hB : 0≤B) (hFB : ∀ n z,‖F₀ n z‖≤B)
    (L : G→ℂ) {K : ℝ} :
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    let g (n : ℕ) (R : J[l n]→M) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) R).re)
    let N n := ((μ n).prod (η n)).withDensity (fun z : E[l n,Ω n] ↦ g n z.1*p n z.2)
    let A n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Ω n ↦ u) (Z n) (b n)
    let S n (u : G) (z : E[l n,Ω n]) := crossoverBulkNormalizedScalarFactor (a n) (ginibreFrameCloseCoordinates z.2.2)
      u (Z n z.2.1) z.1
    let R n (u : G) := (A n u).indicator (S n u)
    let H := complexUnitaryHaar F
    (∀ n,MeasurableSet (A n 1)) →
    (∀ᶠ n in atTop,Integrable (R n 1) (N n) ∧ (∫ z,‖R n 1 z‖ ∂N n)≤K) →
    (∀ u,Tendsto (fun n ↦ ∫ z,F₀ n (u,z)*R n u z ∂N n) atTop (𝓝 (L u))) →
    (∀ᶠ n in atTop,Integrable (fun z : G×E[l n,Ω n] ↦ F₀ n z*R n z.1 z.2) (H.prod (N n))) ∧
      Tendsto (fun n ↦ ∫ z,F₀ n z*R n z.1 z.2 ∂H.prod (N n)) atTop (𝓝 (∫ u,L u ∂H)) := by
  intro μ g N A S R H hCut hBasis hLimit
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n) (W n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n,SFinite (N n) := fun _ ↦ Measure.withDensity.instSFinite
  let Ftest (n : ℕ) (z : G×E[l n,Ω n]) := F₀ n z*R n z.1 z.2
  have hM n : Measurable (Ftest n) := (hF n).mul
    (measurable_crossoverBulkRetainedScalar_joint_anchor (a n) (Z n) (hZ n) (b n) (hCut n))
  have hDom : ∀ᶠ n in atTop,∀ u,Integrable (fun z ↦ Ftest n (u,z)) (N n) ∧
      (∫ z,‖Ftest n (u,z)‖ ∂N n)≤B*K := by
    filter_upwards [hBasis] with n hn u
    have hTu := crossoverBulkRetainedScalar_anchor_transport (η n) (W n) (W n) u (a n) (p n) (hp n) (Z n) (b n)
    have hR₀ : Integrable (R n u) (N n) := by
      have h : Integrable (fun z ↦ R n 1 z-(0:ℂ)) (N n) ↔ Integrable (fun z ↦ R n u z-(0:ℂ)) (N n) :=
        hTu.1 0
      simp only [sub_zero] at h
      exact h.mp hn.1
    have hR₁ : (∫ z,‖R n u z‖ ∂N n)≤K := by
      have h : (∫ z,‖R n 1 z-(0:ℂ)‖ ∂N n)=(∫ z,‖R n u z-(0:ℂ)‖ ∂N n) :=
        hTu.2.1 0
      simp only [sub_zero] at h
      exact h.symm.le.trans hn.2
    have hMajor z : ‖Ftest n (u,z)‖≤B*‖R n u z‖ := by
      change ‖F₀ n (u,z)*R n u z‖≤_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hFB n _) (norm_nonneg _)
    have hMF : Measurable (fun z ↦ Ftest n (u,z)) := (hM n).comp (measurable_const.prodMk measurable_id)
    have hFI : Integrable (fun z ↦ Ftest n (u,z)) (N n) :=
      (hR₀.norm.const_mul B).mono' hMF.aestronglyMeasurable (.of_forall hMajor)
    refine ⟨hFI,(integral_mono hFI.norm (hR₀.norm.const_mul B) hMajor).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hR₁ hB
  have hLim : ∀ᵐ u ∂H,Tendsto (fun n ↦ ∫ z,Ftest n (u,z) ∂N n) atTop (𝓝 (L u)) := .of_forall hLimit
  exact eventually_integrable_and_tendsto_crossoverIntegratedSectionLimit H N Ftest hM L hDom hLim

end NHBandPoisson
