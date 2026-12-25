module

public import NHBandPoisson.GinibreBridgeRotation
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! A central approximate identity selects the exact ordered product constraint. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {G : Type*} [Group G]

def ginibreProductFiber {n : ℕ} (x : Fin n → G) (a : G) : Fin (n+1) → G :=
    Fin.snoc x ((ginibreOrderedFinProduct x)⁻¹*a)

@[simp] theorem ginibreProductFiber_one {n : ℕ} (x : Fin n → G) :
    ginibreProductFiber x 1=ginibreClosedIncrements x := by
  simp only [ginibreProductFiber,ginibreClosedIncrements,mul_one]

@[simp] theorem ginibreOrderedFinProduct_productFiber {n : ℕ} (x : Fin n → G) (a : G) :
    ginibreOrderedFinProduct (ginibreProductFiber x a)=a := by
  rw [ginibreProductFiber,ginibreOrderedFinProduct_snoc,mul_inv_cancel_left]

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_ginibreProductFiber {n : ℕ} :
    Measurable (fun z : (Fin n → G) × G ↦ ginibreProductFiber z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [ginibreProductFiber,Fin.snoc_last]
    exact ((measurable_ginibreOrderedFinProduct n).comp measurable_fst).inv.mul measurable_snd
  | cast j =>
    simp only [ginibreProductFiber,Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_ginibreClosureSmoothing
    (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ] (n : ℕ)
    (k : G → ℝ≥0∞) (hk : Measurable k)
    (F : (Fin (n+1) → G) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Fin (n+1) → G, F x*k (ginibreOrderedFinProduct x)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) =
      ∫⁻ x : Fin n → G, (∫⁻ a, F (ginibreProductFiber x a) ∂μ.withDensity k)
        ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ G) (Fin.last n)
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) (Fin.last n)).symm
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let H (z : G × (Fin n → G)) :=
    F (@Fin.snoc n (fun _ : Fin (n+1) ↦ G) z.2 z.1) *
      k (ginibreOrderedFinProduct z.2*z.1)
  have hCompose : H = fun z ↦ F (e.symm z)*k (ginibreOrderedFinProduct (e.symm z)) := by
    funext z
    simp only [H,e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
      Fin.insertNth_last',ginibreOrderedFinProduct_snoc]
  have hH : Measurable H := by
    rw [hCompose]
    exact (hF.comp e.symm.measurable).mul
      (hk.comp ((measurable_ginibreOrderedFinProduct (n+1)).comp e.symm.measurable))
  calc
    _ = ∫⁻ z, H z ∂μ.prod ν := by
      rw [hCompose]
      exact (he.lintegral_comp_emb e.symm.measurableEmbedding
        (fun x ↦ F x*k (ginibreOrderedFinProduct x))).symm
    _ = _ := by
      rw [lintegral_prod_symm _ hH.aemeasurable]
      apply lintegral_congr
      intro x
      let B := ginibreOrderedFinProduct x
      let g (a : G) := F (ginibreProductFiber x a)
      have hg : Measurable g := hF.comp (measurable_ginibreProductFiber.comp
        (measurable_const.prodMk measurable_id))
      have hKG : Measurable (fun a ↦ k a*g a) := hk.mul hg
      have hTranslate := measurePreserving_mul_left μ B
      have h := lintegral_map (μ:=μ) hKG hTranslate.measurable
      rw [hTranslate.map_eq] at h
      rw [lintegral_withDensity_eq_lintegral_mul _ hk hg]
      change (∫⁻ y, H (y,x) ∂μ)=∫⁻ a, k a*g a ∂μ
      rw [h]
      apply lintegral_congr
      intro y
      change F (@Fin.snoc n (fun _ : Fin (n+1) ↦ G) x y)*k (B*y) =
        k (B*y)*F (ginibreProductFiber x (B*y))
      rw [ginibreProductFiber,← mul_assoc,inv_mul_cancel,one_mul,mul_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem continuous_ginibreProductFiber_fixed {n : ℕ} (x : Fin n → G) :
    Continuous (ginibreProductFiber x) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [ginibreProductFiber,Fin.snoc_last]
    exact continuous_const.mul continuous_id
  | cast j =>
    simp only [ginibreProductFiber,Fin.snoc_castSucc]
    exact continuous_const

theorem tendsto_lintegral_ginibreClosureSmoothing
    (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] (n : ℕ)
    (k : ℕ → G → ℝ≥0∞) (hk : ∀ j, Measurable (k j))
    [∀ j, IsProbabilityMeasure (μ.withDensity (k j))]
    (hApprox : ∀ (h : G → ℝ≥0∞), Continuous h → (∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ a, h a≤C) →
      Tendsto (fun j ↦ ∫⁻ a, h a ∂μ.withDensity (k j)) atTop (𝓝 (h 1)))
    (F : (Fin (n+1) → G) → ℝ≥0∞) (hF : Continuous F) (hFm : Measurable F)
    {C : ℝ≥0∞} (hC : C≠⊤) (hBound : ∀ x, F x≤C) :
    Tendsto (fun j ↦ ∫⁻ x : Fin (n+1) → G, F x*k j (ginibreOrderedFinProduct x)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) atTop
        (𝓝 (∫⁻ x : Fin n → G, F (ginibreClosedIncrements x)
          ∂Measure.pi (fun _ : Fin n ↦ μ))) := by
  simp_rw [lintegral_ginibreClosureSmoothing μ n _ (hk _) F hFm]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ C) ?_ ?_ ?_ ?_
  · intro j
    exact (hFm.comp measurable_ginibreProductFiber).lintegral_prod_right'
  · intro j
    refine Eventually.of_forall fun x ↦ ?_
    calc
      _ ≤ ∫⁻ _a, C ∂μ.withDensity (k j) := lintegral_mono (fun a ↦ hBound (ginibreProductFiber x a))
      _ = _ := by simp
  · simpa only [lintegral_const,measure_univ,mul_one] using hC
  · refine Eventually.of_forall fun x ↦ ?_
    rw [← ginibreProductFiber_one]
    exact hApprox (F ∘ ginibreProductFiber x)
      (hF.comp (continuous_ginibreProductFiber_fixed x)) ⟨C,hC,fun _ ↦ hBound _⟩

end NHBandPoisson
