module

public import NHBandPoisson.GinibreComplexSegmentTranslation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! A complex displacement in one coordinate of a real box is controlled by two faces. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval ENNReal

namespace NHBandPoisson

/-- Integrate an entire function over a real box after a coordinate-wise complex displacement. -/
def ginibreComplexBoxIntegral {n : ℕ} (a b : ℝ) (f : (Fin n → ℂ) → ℂ) (v : Fin n → ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, f (fun j ↦ (x j:ℂ)+v j)
    ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc a b))

def ginibreComplexBoxColumn {n : ℕ} (v : Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : Fin n → ℝ) (z : ℂ) : Fin (n+1) → ℂ :=
  i.insertNth (z+v i) (fun j ↦ (x j:ℂ)+v (i.succAbove j))

private theorem ae_ginibreComplexBox {n : ℕ} (a b : ℝ) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc a b)),
      ∀ j, x j ∈ Icc a b := by
  refine ae_all_iff.mpr fun j ↦ ?_
  exact (Measure.tendsto_eval_ae_ae (i := j) (μ := fun _ : Fin n ↦
    (volume : Measure ℝ).restrict (Ioc a b))).eventually
      ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx ↦ Ioc_subset_Icc_self hx))

private theorem integrable_ginibreComplexBox {n : ℕ} (a b : ℝ)
    (f : (Fin n → ℂ) → ℂ) (hf : Continuous f) (v : Fin n → ℂ) :
    Integrable (fun x : Fin n → ℝ ↦ f (fun j ↦ (x j:ℂ)+v j))
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc a b))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let K : Set (Fin n → ℝ) := {x | ∀ j, x j ∈ Icc a b}
  let g (x : Fin n → ℝ) := f (fun j ↦ (x j:ℂ)+v j)
  have hK : IsCompact K := isCompact_pi_infinite (fun _ ↦ isCompact_Icc)
  have hF : Continuous g := hf.comp (continuous_pi fun j ↦
    (Complex.continuous_ofReal.comp (continuous_apply j)).add continuous_const)
  obtain ⟨C,hC⟩ := hK.bddAbove_image hF.norm.continuousOn
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  apply (integrable_const C).mono' hF.measurable.aestronglyMeasurable
  filter_upwards [ae_ginibreComplexBox (n := n) a b] with x hx
  exact hC ⟨x,hx,rfl⟩

private theorem ginibreComplexBoxColumn_of_insertNth {n : ℕ}
    (i : Fin (n+1)) (a : ℝ) (x : Fin n → ℝ) (v : Fin (n+1) → ℂ) :
    (fun j ↦ ((i.insertNth (α := fun _ ↦ ℝ) a x j : ℝ) : ℂ)+v j) =
      ginibreComplexBoxColumn v i x (a:ℂ) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
  · simp [ginibreComplexBoxColumn]
  · simp [ginibreComplexBoxColumn]

private theorem ginibreComplexBoxIntegral_split {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (f : (Fin (n+1) → ℂ) → ℂ) (hf : Continuous f) (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ginibreComplexBoxIntegral a b f v =
      ∫ x : Fin n → ℝ, (∫ t in a..b, f (ginibreComplexBoxColumn v i x (t:ℂ)))
        ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc a b)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let ν' := Measure.pi (fun _ : Fin (n+1) ↦ μ)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  let g (x : Fin (n+1) → ℝ) := f (fun j ↦ (x j:ℂ)+v j)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hE : MeasurePreserving E ν' (μ.prod ν) := measurePreserving_piFinSuccAbove _ _
  have hG : Integrable g ν' := integrable_ginibreComplexBox a b f hf v
  have hG' := (hE.symm E).integrable_comp_of_integrable hG
  have heq (p : ℝ × (Fin n → ℝ)) : g (E.symm p) = f (ginibreComplexBoxColumn v i p.2 (p.1:ℂ)) := by
    have hh : E.symm p = i.insertNth p.1 p.2 := rfl
    rw [hh]
    unfold g
    rw [ginibreComplexBoxColumn_of_insertNth]
  change (∫ x, g x ∂ν') = _
  rw [← (hE.symm E).integral_comp' g]
  change (∫ p, (g ∘ E.symm) p ∂μ.prod ν) = _
  rw [integral_prod_symm _ hG']
  simp_rw [Function.comp_apply,heq,intervalIntegral.integral_of_le hab]
  rfl

private theorem ginibreComplexBoxIntegral_inner_integrable {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (f : (Fin (n+1) → ℂ) → ℂ) (hf : Continuous f) (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    Integrable (fun x : Fin n → ℝ ↦ ∫ t in a..b, f (ginibreComplexBoxColumn v i x (t:ℂ)))
      (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Ioc a b))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let ν' := Measure.pi (fun _ : Fin (n+1) ↦ μ)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  let g (x : Fin (n+1) → ℝ) := f (fun j ↦ (x j:ℂ)+v j)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hE : MeasurePreserving E ν' (μ.prod ν) := measurePreserving_piFinSuccAbove _ _
  have hG : Integrable g ν' := integrable_ginibreComplexBox a b f hf v
  have hG' := (hE.symm E).integrable_comp_of_integrable hG
  have heq (p : ℝ × (Fin n → ℝ)) : g (E.symm p) = f (ginibreComplexBoxColumn v i p.2 (p.1:ℂ)) := by
    have hh : E.symm p = i.insertNth p.1 p.2 := rfl
    rw [hh]
    unfold g
    rw [ginibreComplexBoxColumn_of_insertNth]
  have h := hG'.integral_prod_right
  simpa only [Function.comp_apply,heq,intervalIntegral.integral_of_le hab] using h

private theorem differentiable_ginibreComplexBoxColumn {n : ℕ} (v : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (x : Fin n → ℝ) : Differentiable ℂ (ginibreComplexBoxColumn v i x) := by
  rw [differentiable_pi]
  intro j
  refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
  · simp only [ginibreComplexBoxColumn,Fin.insertNth_apply_same]
    fun_prop
  · simp only [ginibreComplexBoxColumn,Fin.insertNth_apply_succAbove]
    exact differentiable_const _

/-- Translating one coordinate of a real box by a complex amount costs its face area
times the endpoint bounds from the segment identity. -/
theorem norm_ginibreComplexBoxIntegral_update_sub_le {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (f : (Fin (n+1) → ℂ) → ℂ) (hf : Differentiable ℂ f) (v : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (e : ℂ) {C : ℝ}
    (hFace : ∀ x : Fin n → ℝ, (∀ j, x j∈Icc a b) →
      ∀ s ∈ Icc (0:ℝ) 1,
        ‖f (ginibreComplexBoxColumn v i x ((a:ℂ)+(s:ℂ)*e))‖ ≤ C ∧
        ‖f (ginibreComplexBoxColumn v i x ((b:ℂ)+(s:ℂ)*e))‖ ≤ C) :
    ‖ginibreComplexBoxIntegral a b f (Function.update v i (v i+e))-
      ginibreComplexBoxIntegral a b f v‖ ≤ (b-a)^n*(‖e‖*(C+C)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let v' := Function.update v i (v i+e)
  let g (x : Fin n → ℝ) (z : ℂ) := f (ginibreComplexBoxColumn v i x z)
  let K (x : Fin n → ℝ) := (∫ t in a..b, f (ginibreComplexBoxColumn v' i x (t:ℂ)))-
    ∫ t in a..b, f (ginibreComplexBoxColumn v i x (t:ℂ))
  have heq (x : Fin n → ℝ) (z : ℂ) : ginibreComplexBoxColumn v' i x z =
      ginibreComplexBoxColumn v i x (z+e) := by
    funext j
    refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
    · simp [ginibreComplexBoxColumn,v',add_comm,add_left_comm]
    · simp [ginibreComplexBoxColumn,v',Fin.succAbove_ne]
  have hK : ∀ᵐ x ∂ν, ‖K x‖ ≤ ‖e‖*(C+C) := by
    filter_upwards [ae_ginibreComplexBox (n := n) a b] with x hx
    simp only [K,heq]
    exact norm_integral_ginibreComplexSegment_translate_sub_le (g x)
      (hf.comp (differentiable_ginibreComplexBoxColumn v i x)) a b e
      (fun s hs ↦ (hFace x hx s hs).1) (fun s hs ↦ (hFace x hx s hs).2)
  have hν : ν.real univ=(b-a)^n := by
    simp only [ν,measureReal_def,Measure.pi_univ,μ,Measure.restrict_apply_univ,Real.volume_Ioc,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [ginibreComplexBoxIntegral_split hab f hf.continuous v' i,
    ginibreComplexBoxIntegral_split hab f hf.continuous v i,
    ← integral_sub (ginibreComplexBoxIntegral_inner_integrable hab f hf.continuous v' i)
      (ginibreComplexBoxIntegral_inner_integrable hab f hf.continuous v i)]
  change ‖∫ x : Fin n → ℝ, K x ∂ν‖ ≤ _
  have h := norm_integral_le_of_norm_le_const hK
  rw [hν,mul_comm] at h
  exact h

/-- A whole-box contour shift is controlled by the faces of the intermediate boxes. -/
theorem norm_ginibreComplexBoxIntegral_translate_sub_le {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (f : (Fin (n+1) → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (v e : Fin (n+1) → ℂ) {C : ℝ}
    (hFace : ∀ x t : Fin (n+1) → ℝ, (∀ j, x j ∈ Icc a b) → (∀ j, t j ∈ Icc 0 1) →
      (∃ i, x i = a ∨ x i = b) → ‖f (fun j ↦ (x j : ℂ)+v j+(t j : ℂ)*e j)‖ ≤ C) :
    ‖ginibreComplexBoxIntegral a b f (v+e)-ginibreComplexBoxIntegral a b f v‖ ≤
      (b-a)^n*(C+C)*(∑ j, ‖e j‖) := by
  let shift (s : Finset (Fin (n+1))) (j : Fin (n+1)) := v j + if j ∈ s then e j else 0
  have hStep (s : Finset (Fin (n+1))) (i : Fin (n+1)) (hi : i ∉ s) :
      ‖ginibreComplexBoxIntegral a b f (shift (insert i s))-
        ginibreComplexBoxIntegral a b f (shift s)‖ ≤ (b-a)^n*(C+C)*‖e i‖ := by
    have hShift : shift (insert i s) = Function.update (shift s) i (shift s i + e i) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [shift,hi]
      · simp [shift,hji]
    rw [hShift,mul_assoc,mul_comm (C+C)]
    apply norm_ginibreComplexBoxIntegral_update_sub_le hab f hf
    intro y hy u hu
    let t : Fin (n+1) → ℝ := Function.update (fun j ↦ if j ∈ s then 1 else 0) i u
    have ht (j : Fin (n+1)) : t j ∈ Icc 0 1 := by
      by_cases hji : j = i
      · subst j
        simpa [t] using hu
      · by_cases hj : j ∈ s <;> simp [t,Function.update_of_ne hji,hj]
    have h (c : ℝ) (hc : c ∈ Icc a b) (hEnd : c = a ∨ c = b) :
        ‖f (ginibreComplexBoxColumn (shift s) i y ((c : ℂ)+(u : ℂ)*e i))‖ ≤ C := by
      let x := i.insertNth (α := fun _ ↦ ℝ) c y
      have hx (j : Fin (n+1)) : x j ∈ Icc a b := by
        refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
        · simpa [x] using hc
        · simpa [x] using hy r
      have hX : ginibreComplexBoxColumn (shift s) i y ((c : ℂ)+(u : ℂ)*e i) =
          fun j ↦ (x j : ℂ)+v j+(t j : ℂ)*e j := by
        funext j
        refine Fin.succAboveCases i ?_ (fun r ↦ ?_) j
        · simp [ginibreComplexBoxColumn,x,shift,hi,t,add_right_comm]
        · by_cases hr : i.succAbove r ∈ s <;>
            simp [ginibreComplexBoxColumn,x,shift,t,Fin.succAbove_ne,hr,add_assoc]
      rw [hX]
      exact hFace x t hx ht ⟨i,by simpa [x] using hEnd⟩
    exact ⟨h a ⟨le_rfl,hab⟩ (Or.inl rfl),h b ⟨hab,le_rfl⟩ (Or.inr rfl)⟩
  have hPartial (s : Finset (Fin (n+1))) :
      ‖ginibreComplexBoxIntegral a b f (shift s)-ginibreComplexBoxIntegral a b f v‖ ≤
        (b-a)^n*(C+C)*(∑ j ∈ s, ‖e j‖) := by
    induction s using Finset.induction_on with
    | empty => simp [shift]
    | insert i s hi ih =>
      calc
        _ ≤ ‖ginibreComplexBoxIntegral a b f (shift (insert i s))-
              ginibreComplexBoxIntegral a b f (shift s)‖ +
              ‖ginibreComplexBoxIntegral a b f (shift s)-ginibreComplexBoxIntegral a b f v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
          rw [Finset.sum_insert hi,mul_add]
          exact add_le_add (hStep s i hi) ih
  have hFull : shift Finset.univ = v+e := by
    funext j
    simp [shift,Pi.add_apply]
  simpa only [hFull] using hPartial Finset.univ

end NHBandPoisson
