module

public import NHBandPoisson.CrossoverBulkMovingChartEnergy
public import NHBandPoisson.CrossoverBulkPhysicalChartSize
public import NHBandPoisson.CrossoverBulkWishartChartEnergy
public import NHBandPoisson.CrossoverCenterPositiveFrameCoordinateMoments

/-! Second and fourth moments of the three physical reference fields
control a common chart for the determinant expansion. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

private theorem measurable_closedFrameSize (l : ℕ) (i : J[l]) :
    Measurable (fun x : Fin l→X ↦ ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) x i)) := by
  let f (x : Fin l→X) : (Fin l→X)×(J[l]→X) := (x,0)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  change Measurable ((fun z : (Fin l→X)×(J[l]→X) ↦ crossoverCenterClosedFrameSize (k:=k) z i) ∘ f)
  exact (measurable_crossoverCenterClosedFrameSize k l i).comp hf

private theorem project_energy {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    {μ : Measure E} {ν : Measure D} {f : E→D} (hf : MeasurePreserving f μ ν)
    {g : D→ℝ} (hg : Measurable g) (hI : Integrable g ν) :
    Integrable (g ∘ f) μ ∧ (∫ x,g (f x) ∂μ)=∫ y,g y ∂ν := by
  refine ⟨hf.integrable_comp_of_integrable hI,?_⟩
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable,hf.map_eq]

set_option maxHeartbeats 5800000 in
theorem exists_crossoverBulkJointChartEnergy
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ→ℝ) (hq : ∀ n,0≤q n ∧ q n≤1-δ)
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : ∀ n,1≤l n)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) ((r n+1:ℕ):ℝ)).PosDef)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (Y : ∀ n,Ω n→J[l n]→M) (hY : ∀ n,Measurable (Y n))
    {D : ℝ}
    (hAng₂ : ∀ᶠ n in atTop, Integrable (fun z ↦ ∑ i,‖Y n z i‖^2) (ν n) ∧
      (∫ z,∑ i,‖Y n z i‖^2 ∂ν n)≤D)
    (hAng₄ : ∀ᶠ n in atTop, Integrable (fun z ↦ ∑ i,‖Y n z i‖^4) (ν n))
    (hAng₄₀ : Tendsto (fun n ↦ ∫ z,∑ i,‖Y n z i‖^4 ∂ν n) atTop (𝓝 0)) :
    let W n := ((r n+1:ℕ):ℝ)
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) (k+1))
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    let radius (n : ℕ) (z : (J[l n]→M)×(Ω n×(Fin (l n)→X))) :=
      crossoverBulkPhysicalChartSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1)
    (∀ n i,Measurable (fun z ↦ radius n z i)) ∧
      ∃ b : ℕ→ℝ,(∀ n,0<b n) ∧ Tendsto b atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (ρ n).real {z | ∃ i,b n<radius n z i}) atTop (𝓝 0) ∧
        ∀ e>0,Tendsto (fun n ↦ (ρ n).real {z | e<b n*∑ i,(radius n z i)^2}) atTop (𝓝 0) := by
  intro W κ μ ρ radius
  let S n := J[l n]→M
  let K n := Fin (l n)→X
  let Ω' n := Ω n×K n
  let E n := S n×Ω' n
  let σ n := (ν n).prod (κ n)
  let η n := ginibreScaledWishartLaw (W n) (r n+1) (k+1)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ η n))
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,IsProbabilityMeasure (σ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (κ n)))
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((μ n).prod (σ n)))
  let A (n : ℕ) (p : ℕ) (z : S n) := ∑ i,‖z i-1‖^p
  let B (n : ℕ) (p : ℕ) (z : Ω n) := ∑ i,‖Y n z i‖^p
  let C (n : ℕ) (p : ℕ) (z : K n) := ∑ i,(ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z i))^p
  let F (n : ℕ) (p : ℕ) (z : E n) := ∑ i,(radius n z i)^p
  have hr₀ (n : ℕ) (z : E n) (i : J[l n]) : 0≤radius n z i :=
    (crossoverBulkPhysicalChartSize_bounds (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1) i).1
  have hEval (n : ℕ) (i : J[l n]) : Measurable (fun z : S n ↦ z i) :=
    measurable_pi_apply i
  have hRad (n : ℕ) (i : J[l n]) : Measurable (fun z : S n ↦ ‖z i-1‖) := by
    let f (z : S n) : M := z i-1
    have hf : Measurable f := (hEval n i).sub_const (1:M)
    exact hf.norm
  have hAng (n : ℕ) (i : J[l n]) : Measurable (fun z : Ω n ↦ ‖Y n z i‖) := by
    let f (z : Ω n) : M := Y n z i
    have hf : Measurable f := (hEval n i).comp (hY n)
    exact hf.norm
  have hR (n : ℕ) (i : J[l n]) : Measurable (fun z : E n ↦ radius n z i) := by
    have h₁ (j : J[l n]) : Measurable (fun z : E n ↦ ‖Y n z.2.1 j‖) :=
      (hAng n j).comp (measurable_fst.comp measurable_snd)
    have h₂ (j : J[l n]) : Measurable (fun z : E n ↦ ginibreFrameCoordinateSize
        (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 j)) :=
      (measurable_closedFrameSize (k:=k) (l n) j).comp (measurable_snd.comp measurable_snd)
    change Measurable (fun z : E n ↦ max ‖z.1 i-1‖ (max
      (max ‖Y n z.2.1 i‖ ‖Y n z.2.1 ((finRotate (l n+1)).symm i)‖)
      (max (ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 ((finRotate (l n+1)).symm i)))
        (max (ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 i))
          (ginibreFrameCoordinateSize (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2 (finRotate (l n+1) i)))))))
    exact ((hRad n i).comp measurable_fst).max
      (((h₁ i).max (h₁ _)).max ((h₂ _).max ((h₂ i).max (h₂ _))))
  have hProduct (n p : ℕ) (hA : Integrable (A n p) (μ n))
      (hB : Integrable (B n p) (ν n)) (hC : Integrable (C n p) (κ n)) :
      Integrable (F n p) (ρ n) ∧
        (∫ z,F n p z ∂ρ n)≤(∫ z,A n p z ∂μ n)+2*(∫ z,B n p z ∂ν n)+3*(∫ z,C n p z ∂κ n) := by
    have hIA : MeasurePreserving (Prod.fst : E n→S n) (ρ n) (μ n) := measurePreserving_fst
    have hIB : MeasurePreserving (fun z : E n ↦ z.2.1) (ρ n) (ν n) :=
      (measurePreserving_fst : MeasurePreserving (Prod.fst : Ω' n→Ω n) (σ n) (ν n)).comp
        (measurePreserving_snd : MeasurePreserving (Prod.snd : E n→Ω' n) (ρ n) (σ n))
    have hIC : MeasurePreserving (fun z : E n ↦ z.2.2) (ρ n) (κ n) :=
      (measurePreserving_snd : MeasurePreserving (Prod.snd : Ω' n→K n) (σ n) (κ n)).comp
        (measurePreserving_snd : MeasurePreserving (Prod.snd : E n→Ω' n) (ρ n) (σ n))
    obtain ⟨hAi,hAi'⟩ := project_energy hIA (Finset.measurable_sum _ fun i _ ↦ (hRad n i).pow_const p) hA
    obtain ⟨hBi,hBi'⟩ := project_energy hIB (Finset.measurable_sum _ fun i _ ↦ (hAng n i).pow_const p) hB
    obtain ⟨hCi,hCi'⟩ := project_energy hIC (Finset.measurable_sum _ fun i _ ↦
      (measurable_closedFrameSize (k:=k) (l n) i).pow_const p) hC
    have hAi : Integrable (fun z : E n ↦ A n p z.1) (ρ n) := hAi
    have hBi : Integrable (fun z : E n ↦ B n p z.2.1) (ρ n) := hBi
    have hCi : Integrable (fun z : E n ↦ C n p z.2.2) (ρ n) := hCi
    have hI := (hAi.add (hBi.const_mul (2:ℝ))).add (hCi.const_mul (3:ℝ))
    have hBound (z : E n) : F n p z≤A n p z.1+2*B n p z.2.1+3*C n p z.2.2 :=
      sum_pow_crossoverBulkPhysicalChartSize_le (k:=k) (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y n z.2.1) p
    have hf : Measurable (F n p) := Finset.measurable_sum _ fun i _ ↦ (hR n i).pow_const p
    have hi : Integrable (F n p) (ρ n) := hI.mono' hf.aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hr₀ n z i) _)]
      exact hBound z)
    refine ⟨hi,(integral_mono hi hI hBound).trans_eq ?_⟩
    have hU := integral_add (hAi.add (hBi.const_mul (2:ℝ))) (hCi.const_mul (3:ℝ))
    have hV := integral_add hAi (hBi.const_mul (2:ℝ))
    simp only [Pi.add_apply,integral_const_mul] at hU hV ⊢
    rw [hU,hV,hAi',hBi',hCi']
  let d : ℝ := Fintype.card (Bool×(Fin (k+1)×Fin (k+1)))
  let w₂ : ℝ := 10*d
  let w₄ : ℝ := 1224*d^2
  obtain ⟨v₂,hv₂,hPos₂⟩ := exists_integrable_and_integral_crossoverBulkClosedFrameSize_le hδ hδ₁ k 2 (by decide)
  obtain ⟨v₄,hv₄,hPos₄⟩ := exists_integrable_and_integral_crossoverBulkClosedFrameSize_le hδ hδ₁ k 4 (by decide)
  have hW n : 0<W n := by unfold W; positivity
  have hWlim : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr)
  have hE₂ : ∀ᶠ n in atTop, Integrable (F n 2) (ρ n) ∧
      (∫ z,F n 2 z ∂ρ n)≤(w₂+3*v₂)*(τ+1)+2*D := by
    filter_upwards [hAng₂,hRatio.eventually_le_const (show τ<τ+1 by linarith)] with n hAn hRat
    obtain ⟨hWI,hWM⟩ := integrable_and_integral_crossoverBulkWishartFieldChartEnergy
      (k:=k+1) (r n) (l n) 2 (Or.inl rfl)
    obtain ⟨hPI,hPM⟩ := hPos₂ (l n) (hl n) (hq n).1 (hq n).2 (hW n) (hK n)
    obtain ⟨hI,hM⟩ := hProduct n 2 hWI hAn.1 hPI
    refine ⟨hI,hM.trans ?_⟩
    change (∫ z,A n 2 z ∂μ n)≤w₂*((l n+1:ℕ):ℝ)/(Real.sqrt (W n))^2 at hWM
    simp only [Nat.cast_add,Nat.cast_one] at hWM
    change ((l n+1:ℕ):ℝ)/W n≤τ+1 at hRat
    have hRat' : (l n+1:ℝ)/W n≤τ+1 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hRat
    rw [Real.sq_sqrt (hW n).le,mul_div_assoc] at hWM hPM
    have hw₂ : 0≤w₂ := by unfold w₂ d; positivity
    have hB₁ := hWM.trans (mul_le_mul_of_nonneg_left hRat' hw₂)
    have hB₂ := hPM.trans (mul_le_mul_of_nonneg_left hRat' hv₂)
    linarith only [hB₁,hB₂,hAn.2]
  have hCap₄ : ∀ᶠ n in atTop, Integrable (F n 4) (ρ n) ∧
      (∫ z,F n 4 z ∂ρ n)≤(w₄+3*v₄)*(((l n+1:ℕ):ℝ)/W n)*(W n)⁻¹+2*(∫ z,B n 4 z ∂ν n) := by
    filter_upwards [hAng₄] with n hAn
    obtain ⟨hWI,hWM⟩ := integrable_and_integral_crossoverBulkWishartFieldChartEnergy
      (k:=k+1) (r n) (l n) 4 (Or.inr rfl)
    obtain ⟨hPI,hPM⟩ := hPos₄ (l n) (hl n) (hq n).1 (hq n).2 (hW n) (hK n)
    obtain ⟨hI,hM⟩ := hProduct n 4 hWI hAn hPI
    refine ⟨hI,hM.trans ?_⟩
    change (∫ z,A n 4 z ∂μ n)≤w₄*((l n+1:ℕ):ℝ)/(Real.sqrt (W n))^4 at hWM
    have hPM' : (∫ z,C n 4 z ∂κ n)≤v₄*((l n+1:ℕ):ℝ)/(Real.sqrt (W n))^4 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hPM
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (hW n).le] at hWM hPM'
    calc
      _ ≤ w₄*((l n+1:ℕ):ℝ)/(W n)^2+2*(∫ z,B n 4 z ∂ν n)+3*(v₄*((l n+1:ℕ):ℝ)/(W n)^2) := by
        linarith only [hWM,hPM']
      _ = _ := by
        field_simp [(hW n).ne']
        ring
  have hRate : Tendsto (fun n ↦ (w₄+3*v₄)*(((l n+1:ℕ):ℝ)/W n)*(W n)⁻¹
      +2*(∫ z,B n 4 z ∂ν n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      ((hRatio.const_mul (w₄+3*v₄)).mul (tendsto_inv_atTop_zero.comp hWlim)).add (hAng₄₀.const_mul 2)
  have hE₄ : Tendsto (fun n ↦ ∫ z,F n 4 z ∂ρ n) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦
      pow_nonneg (hr₀ n z i) _) (hCap₄.mono fun _ h ↦ h.2) hRate
  exact ⟨hR,exists_crossoverBulkMovingChartEnergy_of_fourth ρ radius hr₀ (hCap₄.mono fun _ h ↦ h.1) hE₄ hE₂⟩

end NHBandPoisson
