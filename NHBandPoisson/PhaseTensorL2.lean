module

public import NHBandPoisson.PhaseTensorMultiplierBound
public import NHBandPoisson.ComplexL2TensorProduct
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The phase tensor product is realized as functions of independent
phase angles with their tilted product law. -/

@[expose] public section

open MeasureTheory
open scoped TensorProduct ENNReal

namespace NHBandPoisson

noncomputable def phaseProductAngleLaw {n : ℕ} (a : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun j ↦ phaseAngleLaw (a j))

instance instPhaseProductAngleLawProbability {n : ℕ} (a : Fin n → ℝ) :
    IsProbabilityMeasure (phaseProductAngleLaw a) := by
  unfold phaseProductAngleLaw
  letI (j : Fin n) := isProbabilityMeasure_phaseAngleLaw (a j)
  infer_instance

def phaseAngleHeadEquiv (n : ℕ) : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0

theorem phaseAngleHeadEquiv_apply (n : ℕ) (x : Fin (n+1) → ℝ) :
    phaseAngleHeadEquiv n x=(x 0,fun i ↦ x i.succ) := rfl

theorem measurePreserving_phaseAngleHeadEquiv {n : ℕ} (a : Fin (n+1) → ℝ) :
    MeasurePreserving (phaseAngleHeadEquiv n) (phaseProductAngleLaw a)
      ((phaseAngleLaw (a 0)).prod (phaseProductAngleLaw (fun i ↦ a i.succ))) := by
  letI (j : Fin (n+1)) := isProbabilityMeasure_phaseAngleLaw (a j)
  exact measurePreserving_piFinSuccAbove (fun j ↦ phaseAngleLaw (a j)) 0

noncomputable def phaseTensorToProductL2 :
    (n : ℕ) → (a : Fin n → ℝ) → phaseTensorProduct n a →ₗᵢ[ℂ] Lp ℂ 2 (phaseProductAngleLaw a)
  | 0, a =>
    { toLinearMap := Lp.constₗ 2 (phaseProductAngleLaw a) ℂ
      norm_map' c := by
        change ‖Lp.const 2 (phaseProductAngleLaw a) c‖=‖c‖
        rw [Lp.norm_const (p := 2) (μ := phaseProductAngleLaw a) (c := c) (by norm_num),
          probReal_univ,Real.one_rpow,mul_one] }
  | n+1, a =>
    letI := isProbabilityMeasure_phaseAngleLaw (a 0)
    let a' (j : Fin n) := a j.succ
    (Lp.compMeasurePreservingₗᵢ ℂ (phaseAngleHeadEquiv n) (measurePreserving_phaseAngleHeadEquiv a)).comp
      ((complexL2TensorIsometry (phaseAngleLaw (a 0)) (phaseProductAngleLaw a')).comp
        (TensorProduct.mapIsometry (LinearIsometry.id : Lp ℂ 2 (phaseAngleLaw (a 0)) →ₗᵢ[ℂ]
          Lp ℂ 2 (phaseAngleLaw (a 0)))
          (phaseTensorToProductL2 n a')))

theorem phaseTensorToProductL2_zero_ae (a : Fin 0 → ℝ) (c : ℂ) :
    ⇑(phaseTensorToProductL2 0 a c)=ᵐ[phaseProductAngleLaw a] fun _ ↦ c :=
  Lp.coeFn_const 2 (phaseProductAngleLaw a) c

theorem phaseTensorToProductL2_tmul_ae {n : ℕ} (a : Fin (n+1) → ℝ)
    (f : Lp ℂ 2 (phaseAngleLaw (a 0)))
    (g : phaseTensorProduct n (fun j ↦ a j.succ)) :
    ⇑(phaseTensorToProductL2 (n+1) a (f ⊗ₜ[ℂ] g))=ᵐ[phaseProductAngleLaw a]
      fun p ↦ f (p 0)*phaseTensorToProductL2 n (fun j ↦ a j.succ) g (fun j ↦ p j.succ) := by
  letI := isProbabilityMeasure_phaseAngleLaw (a 0)
  let a' (j : Fin n) := a j.succ
  let G := phaseTensorToProductL2 n a' g
  let Q := complexL2TensorIsometry (phaseAngleLaw (a 0)) (phaseProductAngleLaw a') (f ⊗ₜ[ℂ] G)
  let hE := measurePreserving_phaseAngleHeadEquiv a
  have h₀ : phaseTensorToProductL2 (n+1) a (f ⊗ₜ[ℂ] g) =
      Lp.compMeasurePreserving (phaseAngleHeadEquiv n) hE Q := by
    rw [phaseTensorToProductL2]
    simp [Q,G,TensorProduct.map_tmul]
    rfl
  rw [h₀]
  refine (Lp.coeFn_compMeasurePreserving Q hE).trans ?_
  exact hE.quasiMeasurePreserving.ae_eq_comp (complexL2TensorIsometry_tmul_ae f G)

end NHBandPoisson
