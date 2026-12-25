module

public import NHBandPoisson.UnitaryHaarSymmetries
public import NHBandPoisson.DiagonalDensity
public import Mathlib.MeasureTheory.Group.Prod

/-! The free group increments and their initial position have product Haar law. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {G : Type*} [Group G]

/-- On an ordered path of vertices, keep the first position and take the successive relative positions. -/
def ginibrePathIncrements (n : ℕ) (x : Fin (n+1) → G) : Fin (n+1) → G :=
  Fin.cons (x 0) (fun i ↦ (x i.castSucc)⁻¹*x i.succ)

@[simp] theorem ginibrePathIncrements_zero (n : ℕ) (x : Fin (n+1) → G) :
    ginibrePathIncrements n x 0 = x 0 :=
  Fin.cons_zero _ _

@[simp] theorem ginibrePathIncrements_succ (n : ℕ) (x : Fin (n+1) → G) (i : Fin n) :
    ginibrePathIncrements n x i.succ = (x i.castSucc)⁻¹*x i.succ :=
  Fin.cons_succ _ _ _

private theorem ginibrePathIncrements_castSucc (n : ℕ) (x : Fin (n+2) → G) (i : Fin (n+1)) :
    ginibrePathIncrements (n+1) x i.castSucc =
      ginibrePathIncrements n (fun j ↦ x j.castSucc) i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · rw [show j.succ.castSucc = j.castSucc.succ from rfl]
    simp

private theorem ginibrePathIncrements_last (n : ℕ) (x : Fin (n+2) → G) :
    ginibrePathIncrements (n+1) x (Fin.last (n+1)) =
      (x (Fin.last n).castSucc)⁻¹*x (Fin.last (n+1)) := by
  rw [← Fin.succ_last n,ginibrePathIncrements_succ]

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
private theorem piFinSuccAbove_last_apply (n : ℕ) (x : Fin (n+1) → G) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ G) (Fin.last n) x =
      (x (Fin.last n), fun i ↦ x i.castSucc) := by
  unfold MeasurableEquiv.piFinSuccAbove
  change (x (Fin.last n), fun i ↦ x ((Fin.last n).succAbove i)) = _
  rw [Fin.succAbove_last]

/-- Under product Haar measure the open path increments remain independent Haar variables. -/
theorem measurePreserving_ginibrePathIncrements (μ : Measure G)
    [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] (n : ℕ) :
    MeasurePreserving (ginibrePathIncrements (G:=G) n)
      (Measure.pi (fun _ : Fin (n+1) ↦ μ)) (Measure.pi (fun _ : Fin (n+1) ↦ μ)) := by
  induction n with
  | zero =>
    have h : ginibrePathIncrements (G:=G) 0 = id := by
      funext x i
      have hi : i = 0 := Fin.eq_zero _
      simp [hi]
    rw [h]
    exact MeasurePreserving.id _
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin (n+1) ↦ μ)
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) ↦ G) (Fin.last (n+1))
    have hE : MeasurePreserving E (Measure.pi (fun _ : Fin (n+2) ↦ μ)) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove _ _
    let S (p : (Fin (n+1) → G) × G) :=
      (ginibrePathIncrements n p.1,(p.1 (Fin.last n))⁻¹*p.2)
    have hS : MeasurePreserving S (ν.prod μ) (ν.prod μ) :=
      ih.skew_product (g:=fun xs x ↦ (xs (Fin.last n))⁻¹*x)
        (((measurable_pi_apply _).comp measurable_fst).inv.mul measurable_snd)
        (Filter.Eventually.of_forall fun x ↦ (measurePreserving_mul_left μ (x (Fin.last n))⁻¹).map_eq)
    have h := (hE.symm E).comp (measurePreserving_swap.comp (hS.comp (measurePreserving_swap.comp hE)))
    have hEq : (⇑E.symm ∘ (Prod.swap ∘ (S ∘ (Prod.swap ∘ ⇑E)))) = ginibrePathIncrements (G:=G) (n+1) := by
      funext x
      apply E.injective
      simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
      change Prod.swap (S (Prod.swap (E x))) = E (ginibrePathIncrements (n+1) x)
      simp only [E,piFinSuccAbove_last_apply,Prod.swap_prod_mk,S,ginibrePathIncrements_last]
      congr 1
      funext i
      exact (ginibrePathIncrements_castSucc n x i).symm
    rw [hEq] at h
    exact h

/-- The integral of a product of free increment weights is an exact power of the one-step integral. -/
theorem lintegral_ginibrePathIncrements_prod (μ : Measure G)
    [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] (n : ℕ) (f : G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin (n+1) → G, ∏ i : Fin n, f ((x i.castSucc)⁻¹*x i.succ)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) = (∫⁻ y, f y ∂μ)^n := by
  let _ : MeasureSpace G := ⟨μ⟩
  let _ : IsProbabilityMeasure (volume : Measure G) := inferInstanceAs (IsProbabilityMeasure μ)
  let g : Fin (n+1) → G → ℝ≥0∞ := Fin.cons (fun _ ↦ 1) (fun _ ↦ f)
  let H (x : Fin (n+1) → G) := ∏ i, g i (x i)
  have hg (i : Fin (n+1)) : Measurable (g i) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact hf
  have hH : Measurable H := Finset.measurable_prod _ (fun i _ ↦ (hg i).comp (measurable_pi_apply i))
  have hp := measurePreserving_ginibrePathIncrements μ n
  have hEq (x : Fin (n+1) → G) : H (ginibrePathIncrements n x) =
      ∏ i : Fin n, f ((x i.castSucc)⁻¹*x i.succ) := by
    simp only [H,g,Fin.prod_univ_succ,Fin.cons_zero,one_mul,Fin.cons_succ,ginibrePathIncrements_succ]
  simp_rw [← hEq]
  rw [hp.lintegral_comp hH]
  change (∫⁻ x : Fin (n+1) → G, ∏ i, g i (x i)) = _
  rw [lintegral_pi_prod g hg,Fin.prod_univ_succ]
  simp only [g,Fin.cons_zero,Fin.cons_succ,lintegral_one,measure_univ,one_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rfl

end NHBandPoisson
