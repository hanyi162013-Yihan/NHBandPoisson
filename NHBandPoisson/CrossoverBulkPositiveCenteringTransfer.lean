module

public import NHBandPoisson.CrossoverBulkPositiveTraceCoupling
public import NHBandPoisson.CrossoverBulkPositiveReferenceLaw

/-! Removing the spatial mean of the unrestricted positive
reference changes the extensive trace by a vanishing amount. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "I" => (Fin (k+1)×Fin (k+1))

set_option maxHeartbeats 8500000 in
theorem exists_integrable_and_integral_norm_crossoverBulkPhysicalPositiveTrace_centering_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ (l : ℕ),3≤l+1 → ∀ (a : ℂ),δ≤1-‖a‖^2 → ∀ {W : ℝ},0<W →
      let w := crossoverScalarARWeight (‖a‖^2) (l+1)
      let μ := Measure.pi (fun _ : J[l]×I ↦ gaussianReal 0 1)
      let X₁ := crossoverBulkPositiveGaussianReference (k:=k) (l:=l) w W
      let X₂ := crossoverBulkPositiveGaussianReference (k:=k) (l:=l) (crossoverPinnedScalarFilter (l+1) w) W
      let f (z : J[l]×I→ℝ) := crossoverBulkPhysicalPositiveTrace a (X₁ z)-
        crossoverBulkPhysicalPositiveTrace a (X₂ z)
      Integrable f μ ∧
        (∫ z,‖f z‖ ∂μ)≤C*Real.sqrt (W⁻¹)*Real.sqrt (((l+1:ℕ):ℝ)/W) := by
  obtain ⟨A,B,hA,hB,hMom⟩ := exists_crossoverBulkPositiveCoupling_coordinateEnergy (k:=k) hδ hδ₁
  obtain ⟨D,hD,hStab⟩ := exists_integrable_and_integral_norm_sub_crossoverBulkPhysicalPositiveTrace_le (k:=k) hδ
  let T := (hermitianMatrixReadoutLinear (k+1)).toContinuousLinearMap
  let E := ‖T‖^2*((k+1:ℕ):ℝ)^2*(12/δ^2)^2
  let B₀ := 2*(B+E)
  have hE : 0≤E := by unfold E; positivity
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  refine ⟨D*Real.sqrt E*(Real.sqrt B+Real.sqrt B₀),by positivity,?_⟩
  intro l hl a ha W hW w μ X₁ X₂ f
  let q := ‖a‖^2
  have hq₀ : 0≤q := sq_nonneg _
  have hq₁ : q≤1-δ := by unfold q; linarith only [ha]
  let ρ := crossoverHierarchicalFrameCoupling l q W (k+1)
  let P (x : J[l]→X) := ∑ i,‖x i‖^2
  have hP : Measurable P := Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).norm.pow_const 2
  have hX₁ : Measurable X₁ := measurable_crossoverBulkPositiveGaussianReference _ _
  have hX₂ : Measurable X₂ := measurable_crossoverBulkPositiveGaussianReference _ _
  have hSnd : ρ.map Prod.snd=μ.map X₁ :=
    map_snd_crossoverHierarchicalFrameCoupling_eq_crossoverBulkPositiveGaussianReference hq₀ hδ hδ₁ hq₁ hW
      (by omega : 2≤l+1)
  obtain ⟨_,hIL,hIR,hLR⟩ := hMom l (by omega : 1≤l) hq₀ hq₁ hW
  have hI₁ : Integrable (fun z ↦ P (X₁ z)) μ := by
    apply (integrable_map_measure hP.aestronglyMeasurable hX₁.aemeasurable).mp
    rw [← hSnd]
    exact (integrable_map_measure hP.aestronglyMeasurable measurable_snd.aemeasurable).mpr hIR
  have hM₁ : (∫ z,P (X₁ z) ∂μ)≤B*((l+1:ℕ):ℝ)/W := by
    have h₁ : (∫ z,P (X₁ z) ∂μ)=(∫ y,P y ∂μ.map X₁) :=
      (integral_map hX₁.aemeasurable hP.aestronglyMeasurable).symm
    have h₂ : (∫ y,P y ∂ρ.map Prod.snd)=(∫ z,P z.2 ∂ρ) :=
      integral_map measurable_snd.aemeasurable hP.aestronglyMeasurable
    rw [h₁,← hSnd,h₂]
    exact (le_add_of_nonneg_left (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hLR
  let e (z : J[l]×I→ℝ) := ∑ i,‖X₁ z i-X₂ z i‖^2
  have hCenter := integrable_and_integral_crossoverBulkPositiveGaussianReference_centering_le (k:=k) (l:=l) w hW
  have hw : |∑ j ∈ Finset.range (l+1),w j|≤12/δ^2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := sum_abs_crossoverScalarARWeight_tail_le hq₀ hδ hδ₁ hq₁ (Nat.succ_pos l) (Nat.zero_le (l+1))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h
    exact h
  have hErr : (∫ z,e z ∂μ)≤E/W := by
    refine hCenter.2.trans ?_
    have hw' : (∑ j ∈ Finset.range (l+1),w j)^2≤(12/δ^2)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (sq_nonneg _))
      (by positivity : 0≤‖T‖^2/W)).trans_eq (by unfold E; ring)
  have hEnergy (z : J[l]×I→ℝ) : P (X₂ z)≤2*(P (X₁ z)+e z) := by
    unfold P e
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := norm_sub_le (X₁ z i) (X₁ z i-X₂ z i)
    rw [sub_sub_cancel] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (by nlinarith only [sq_nonneg (‖X₁ z i‖-‖X₁ z i-X₂ z i‖)])
  have hUp : Integrable (fun z ↦ 2*(P (X₁ z)+e z)) μ := (hI₁.add hCenter.1).const_mul 2
  have hI₂ : Integrable (fun z ↦ P (X₂ z)) μ := by
    refine hUp.mono' (hP.comp hX₂).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hEnergy z
  have hM₂ : (∫ z,P (X₂ z) ∂μ)≤B₀*(((l+1:ℕ):ℝ)/W) := by
    have hEL : E/W≤E*((l+1:ℕ):ℝ)/W :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right hE (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le l))) hW.le
    calc
      _ ≤ ∫ z,2*(P (X₁ z)+e z) ∂μ := integral_mono hI₂ hUp hEnergy
      _ = 2*((∫ z,P (X₁ z) ∂μ)+(∫ z,e z ∂μ)) := by
        rw [integral_const_mul,integral_add hI₁ hCenter.1]
      _ ≤ 2*(B*((l+1:ℕ):ℝ)/W+E*((l+1:ℕ):ℝ)/W) :=
        mul_le_mul_of_nonneg_left (add_le_add hM₁ (hErr.trans hEL)) (by norm_num)
      _ = _ := by unfold B₀; ring
  have hSt := hStab l hl a ha μ X₁ X₂ hX₁ hX₂ hCenter.1 hI₁ hI₂
  refine ⟨hSt.1,hSt.2.trans ?_⟩
  change D*(Real.sqrt (∫ z,e z ∂μ)*(Real.sqrt (∫ z,P (X₁ z) ∂μ)+Real.sqrt (∫ z,P (X₂ z) ∂μ)))≤_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hErr)
    (add_le_add (Real.sqrt_le_sqrt hM₁) (Real.sqrt_le_sqrt hM₂)) (by positivity) (Real.sqrt_nonneg _)) hD).trans_eq ?_
  rw [div_eq_mul_inv E,Real.sqrt_mul hE,mul_div_assoc,Real.sqrt_mul hB,Real.sqrt_mul hB₀]
  ring

end NHBandPoisson
