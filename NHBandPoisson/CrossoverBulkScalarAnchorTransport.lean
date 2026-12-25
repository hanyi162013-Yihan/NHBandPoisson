module

public import NHBandPoisson.CrossoverBulkWishartAnchorCovariance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The same tilted law and retained scalar statistics apply at every
initial unitary, by a measure-preserving change of radial coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V" => J×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "E[" Ω "]" => (J→M)×(Ω×(Fin l→X))

theorem crossoverBulkConjugateRadial_symm (v : U) (S : M) :
    crossoverBulkConjugateRadial v⁻¹ (crossoverBulkConjugateRadial v S)=S := by
  unfold crossoverBulkConjugateRadial
  rw [show (v⁻¹).val=v.valᴴ from rfl,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.mul_one]
  rw [← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]

def crossoverBulkConjugateRadialEquiv (v : U) : (J→M) ≃ᵐ (J→M) where
  toFun R := crossoverBulkConjugateRadial v ∘ R
  invFun R := crossoverBulkConjugateRadial v⁻¹ ∘ R
  left_inv R := funext fun i ↦ crossoverBulkConjugateRadial_symm v (R i)
  right_inv R := funext fun i ↦ by
    change crossoverBulkConjugateRadial v (crossoverBulkConjugateRadial v⁻¹ (R i))=R i
    simpa only [inv_inv] using crossoverBulkConjugateRadial_symm v⁻¹ (R i)
  measurable_toFun := measurable_pi_iff.mpr fun i ↦
    (continuous_crossoverBulkConjugateRadial v).measurable.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    (continuous_crossoverBulkConjugateRadial v⁻¹).measurable.comp (measurable_pi_apply i)

theorem measurePreserving_crossoverBulkConjugateRadialEquiv_prod_withDensity
    {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω) [SFinite η]
    (W : ℝ) (r : ℕ) (v : U) (a : ℂ) (g : Ω→ℝ≥0∞) (hg : Measurable g) :
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W r (k+1))
    let w (R : J→M) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a R).re)
    let N := (μ.prod η).withDensity (fun p : (J→M)×Ω ↦ w p.1*g p.2)
    MeasurePreserving (MeasurableEquiv.prodCongr (crossoverBulkConjugateRadialEquiv (l:=l) v)
      (MeasurableEquiv.refl Ω)) N N := by
  intro μ w N
  have hW : Measurable w := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l) a)).exp).ennreal_ofReal
  let : IsProbabilityMeasure (ginibreScaledWishartLaw W r (k+1)) := by
    unfold ginibreScaledWishartLaw
    have h : Measurable (fun R : M ↦ (W⁻¹:ℝ) • R) :=
      (continuous_id.const_smul (W⁻¹:ℝ) : Continuous ((W⁻¹:ℝ) • (id:M→M))).measurable
    exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let e := MeasurableEquiv.prodCongr (crossoverBulkConjugateRadialEquiv (l:=l) v) (MeasurableEquiv.refl Ω)
  have he : MeasurePreserving e (μ.prod η) (μ.prod η) := by
    change MeasurePreserving (Prod.map (fun R : J→M ↦ crossoverBulkConjugateRadial v ∘ R) id) _ _
    exact (measurePreserving_crossoverBulkConjugateWishartField W r v).prod (MeasurePreserving.id η)
  let d (p : (J→M)×Ω) := w p.1*g p.2
  have hd : Measurable d := (hW.comp measurable_fst).mul (hg.comp measurable_snd)
  have hD : d ∘ e=d := by
    funext p
    change ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a
      (crossoverBulkConjugateRadial v ∘ p.1)).re)*g p.2=_
    rw [crossoverBulkShiftedScalarFirstTrace_conj]
  refine ⟨e.measurable,?_⟩
  change ((μ.prod η).withDensity d).map e=(μ.prod η).withDensity d
  simpa only [hD] using map_withDensity_comp_of_measurePreserving he hd

set_option maxHeartbeats 9800000 in
theorem crossoverBulkRetainedScalar_anchor_transport
    {Ω : Type*} [MeasurableSpace Ω] (η : Measure (Ω×(Fin l→X))) [SFinite η]
    (W : ℝ) (r : ℕ) (v : U) (a : ℂ) (g : Ω×(Fin l→X)→ℝ≥0∞) (hg : Measurable g)
    (Z : Ω→V) (b : ℝ) :
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W r (k+1))
    let w (R : J→M) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a R).re)
    let N := (μ.prod η).withDensity (fun p : E[Ω] ↦ w p.1*g p.2)
    let C (u : U) := crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ u) Z b
    let S (u : U) (p : E[Ω]) := crossoverBulkNormalizedScalarFactor a
      (ginibreFrameCloseCoordinates p.2.2) u (Z p.2.1) p.1
    let R (u : U) := (C u).indicator (S u)
    (∀ c : ℂ, Integrable (fun p ↦ R 1 p-c) N ↔ Integrable (fun p ↦ R v p-c) N) ∧
    (∀ c : ℂ,(∫ p,‖R 1 p-c‖ ∂N)=(∫ p,‖R v p-c‖ ∂N)) ∧
    ∀ H : Ω×(Fin l→X)→ℂ,(∫ p,H p.2*R 1 p ∂N)=(∫ p,H p.2*R v p ∂N) := by
  intro μ w N C S R
  let e := MeasurableEquiv.prodCongr (crossoverBulkConjugateRadialEquiv (l:=l) v)
    (MeasurableEquiv.refl (Ω×(Fin l→X)))
  have he : MeasurePreserving e N N :=
    measurePreserving_crossoverBulkConjugateRadialEquiv_prod_withDensity η W r v a g hg
  have hE (p : E[Ω]) : e p=(crossoverBulkConjugateRadial v ∘ p.1,(p.2.1,p.2.2)) := by
    cases p with
    | mk s z =>
      cases z
      rfl
  have hR (p : E[Ω]) : R v (e p)=R 1 p := by
    have hC : e p∈C v ↔ p∈C 1 := by
      rw [hE]
      unfold C
      have h := mem_crossoverBulkRetainedNormalizedChart_anchor_conj v (fun _ : Ω ↦ (1:U)) Z b
        p.1 p.2.1 p.2.2
      simpa only [mul_one] using h
    have hS : S v (e p)=S 1 p := by
      rw [hE]
      unfold S
      have h := crossoverBulkNormalizedScalarFactor_anchor_conj a (ginibreFrameCloseCoordinates p.2.2)
        v 1 (Z p.2.1) p.1
      simpa only [mul_one] using h
    by_cases hp : p∈C 1
    · change (C v).indicator (S v) (e p)=(C 1).indicator (S 1) p
      rwa [indicator_of_mem (hC.mpr hp),indicator_of_mem hp]
    · change (C v).indicator (S v) (e p)=(C 1).indicator (S 1) p
      rw [indicator_of_notMem (fun h ↦ hp (hC.mp h)),indicator_of_notMem hp]
  refine ⟨?_,?_,?_⟩
  · intro c
    have hComp : (fun p ↦ R v p-c) ∘ e=(fun p ↦ R 1 p-c) :=
      funext fun p ↦ congrArg (·-c) (hR p)
    have h := he.integrable_comp_emb e.measurableEmbedding (g:=fun p ↦ R v p-c)
    rw [hComp] at h
    exact h
  · intro c
    simpa only [hR] using he.integral_comp' (fun p ↦ ‖R v p-c‖)
  · intro H
    have he₂ (p : E[Ω]) : (e p).2=p.2 := rfl
    simpa only [hR,he₂] using he.integral_comp' (fun p ↦ H p.2*R v p)

end NHBandPoisson
