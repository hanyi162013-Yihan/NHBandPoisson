module

public import NHBandPoisson.GinibreBridgeConvolution
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Group.Measure

/-! A cyclic rotation preserves the free Haar coordinates of a product-closed bridge. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G]

theorem ginibreOrderedFinProduct_snoc {n : ℕ} (x : Fin n → G) (z : G) :
    ginibreOrderedFinProduct (Fin.snoc x z)=ginibreOrderedFinProduct x*z := by
  rw [ginibreOrderedFinProduct,List.ofFn_succ',List.prod_concat]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,ginibreOrderedFinProduct]

def ginibreClosedIncrements {n : ℕ} (x : Fin n → G) : Fin (n+1) → G :=
  Fin.snoc x (ginibreOrderedFinProduct x)⁻¹

def ginibreFreeBridgeRotate {n : ℕ} (x : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.snoc (fun i : Fin n ↦ x i.succ) (ginibreOrderedFinProduct x)⁻¹

theorem ginibreOrderedFinProduct_freeBridgeRotate {n : ℕ} (x : Fin (n+1) → G) :
    ginibreOrderedFinProduct (ginibreFreeBridgeRotate x)=(x 0)⁻¹ := by
  rw [ginibreFreeBridgeRotate,ginibreOrderedFinProduct_snoc,ginibreOrderedFinProduct_succ x,mul_inv_rev]
  group

theorem ginibreClosedIncrements_freeBridgeRotate {n : ℕ} (x : Fin (n+1) → G) :
    ginibreClosedIncrements (ginibreFreeBridgeRotate x) =
      ginibreClosedIncrements x ∘ finRotate (n+2) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp only [ginibreClosedIncrements,Fin.snoc_last,ginibreOrderedFinProduct_freeBridgeRotate,
      inv_inv,Function.comp_apply,finRotate_last,Fin.snoc_apply_zero]
  | cast j =>
    have h : finRotate (n+2) j.castSucc=j.succ := by
      apply Fin.ext
      rw [finRotate_of_lt (show (j.castSucc:ℕ)<n+1 from j.isLt)]
      rfl
    simp only [ginibreClosedIncrements,Fin.snoc_castSucc,Function.comp_apply,h]
    induction j using Fin.lastCases with
    | last =>
      rw [ginibreFreeBridgeRotate,Fin.snoc_last,show (Fin.last n).succ=Fin.last (n+1) from rfl,
        Fin.snoc_last]
    | cast j =>
      rw [ginibreFreeBridgeRotate,Fin.snoc_castSucc,
        show j.castSucc.succ=j.succ.castSucc from Fin.ext rfl,Fin.snoc_castSucc]

theorem ginibreClosedBridgeWeight_freeBridgeRotate {n : ℕ} (p : ℝ → G → ℝ≥0∞)
    (τ : ℝ) (x : Fin (n+1) → G) :
    ginibreClosedBridgeWeight p τ (ginibreFreeBridgeRotate x)=ginibreClosedBridgeWeight p τ x := by
  have h (y : Fin (n+1) → G) : ginibreClosedBridgeWeight p τ y =
      ∏ i, p τ (ginibreClosedIncrements y i) := by
    rw [ginibreClosedBridgeWeight,ginibreBridgeTailWeight,one_mul,
      Fin.prod_univ_castSucc (fun i ↦ p τ (ginibreClosedIncrements y i))]
    simp only [ginibreClosedIncrements,Fin.snoc_castSucc,Fin.snoc_last]
  rw [h,h,ginibreClosedIncrements_freeBridgeRotate]
  exact Equiv.prod_comp (finRotate (n+2)) (fun i ↦ p τ (ginibreClosedIncrements x i))

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

private theorem measurePreserving_rotateHead {X : Type*} [MeasurableSpace X]
    (μ : Measure G) (ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    [IsInvInvariant μ] [IsMulRightInvariant μ] {b : X → G} (hb : Measurable b) :
    MeasurePreserving (fun z : G × X ↦ ((z.1*b z.2)⁻¹,z.2)) (μ.prod ν) (μ.prod ν) := by
  let T (z : G × X) := ((z.1*b z.2)⁻¹,z.2)
  have hT : Measurable T := (measurable_fst.mul (hb.comp measurable_snd)).inv.prodMk measurable_snd
  refine ⟨hT,Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hT]
  change (∫⁻ z, (f ∘ T) z ∂μ.prod ν)=∫⁻ z, f z ∂μ.prod ν
  rw [lintegral_prod_symm _ (hf.comp hT).aemeasurable,lintegral_prod_symm _ hf.aemeasurable]
  apply lintegral_congr
  intro y
  have h := (measurePreserving_inv μ).comp (measurePreserving_mul_right μ (b y))
  change (∫⁻ x, f ((x*b y)⁻¹,y) ∂μ)=∫⁻ x, f (x,y) ∂μ
  have hf' : Measurable (fun x : G ↦ f (x,y)) := hf.comp (measurable_id.prodMk measurable_const)
  have hM := lintegral_map (μ:=μ) hf' h.measurable
  rw [h.map_eq] at hM
  exact hM.symm

theorem measurePreserving_ginibreFreeBridgeRotate
    (μ : Measure G) [SigmaFinite μ] [IsInvInvariant μ] [IsMulRightInvariant μ] (n : ℕ) :
    MeasurePreserving (@ginibreFreeBridgeRotate G _ n)
      (Measure.pi (fun _ : Fin (n+1) ↦ μ)) (Measure.pi (fun _ : Fin (n+1) ↦ μ)) := by
  let μs := Measure.pi (fun _ : Fin (n+1) ↦ μ)
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ G) 0
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ G) (Fin.last n)
  have he : MeasurePreserving e μs (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0
  have hE : MeasurePreserving E.symm (μ.prod ν) μs :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) (Fin.last n)).symm
  have h := hE.comp ((measurePreserving_rotateHead μ ν
    (measurable_ginibreOrderedFinProduct n)).comp he)
  convert h using 1
  funext x
  unfold ginibreFreeBridgeRotate
  change Fin.snoc (fun i : Fin n ↦ x i.succ) (ginibreOrderedFinProduct x)⁻¹ =
    E.symm (((e x).1*ginibreOrderedFinProduct ((e x).2))⁻¹,(e x).2)
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_last']
  change Fin.snoc (fun i : Fin n ↦ x i.succ) (ginibreOrderedFinProduct x)⁻¹ =
    @Fin.snoc n (fun _ : Fin (n+1) ↦ G) (fun i : Fin n ↦ x ((0 : Fin (n+1)).succAbove i))
      ((x 0*ginibreOrderedFinProduct (fun i : Fin n ↦ x ((0 : Fin (n+1)).succAbove i)))⁻¹)
  rw [ginibreOrderedFinProduct_succ x]
  simp only [Fin.zero_succAbove]

theorem measurePreserving_ginibreClosedBridge_rotate
    (μ : Measure G) [SigmaFinite μ] [IsInvInvariant μ] [IsMulRightInvariant μ]
    (p : ℝ → G → ℝ≥0∞) {τ : ℝ} (hp : Measurable (p τ)) (n : ℕ) :
    let ν := (Measure.pi (fun _ : Fin (n+1) ↦ μ)).withDensity (ginibreClosedBridgeWeight p τ)
    MeasurePreserving (@ginibreFreeBridgeRotate G _ n) ν ν := by
  let μs := Measure.pi (fun _ : Fin (n+1) ↦ μ)
  let ρ := (ginibreClosedBridgeWeight p τ : (Fin (n+1) → G) → ℝ≥0∞)
  let R := @ginibreFreeBridgeRotate G _ n
  have hR := measurePreserving_ginibreFreeBridgeRotate μ n
  have hρ : Measurable ρ :=
    (measurable_ginibreBridgeTailWeight hp hp).comp (measurable_const.prodMk measurable_id)
  refine ⟨hR.measurable,Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hR.measurable]
  change (∫⁻ x, (f ∘ R) x ∂μs.withDensity ρ)=∫⁻ x, f x ∂μs.withDensity ρ
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ (hf.comp hR.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  calc
    _ = ∫⁻ x, (ρ*f) (R x) ∂μs := by
      apply lintegral_congr
      intro x
      change ρ x*f (R x)=ρ (R x)*f (R x)
      rw [show ρ (R x)=ρ x from ginibreClosedBridgeWeight_freeBridgeRotate p τ x]
    _ = _ := by
      have h := lintegral_map (μ:=μs) (hρ.mul hf) hR.measurable
      have hMap : μs.map R=μs := hR.map_eq
      rw [hMap] at h
      exact h.symm

end NHBandPoisson
