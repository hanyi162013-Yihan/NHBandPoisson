module

public import NHBandPoisson.CrossoverBulkPositiveTraceStability

/-! The squared-mean field estimates transfer the extensive
positive trace between coupled ensembles. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Fin.CommRing

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "J" => J[l]
local notation "X" => HermitianMatrixCoordinates (k+1)

private theorem continuous_crossoverBulkPositiveNeighborField_at (i : J) :
    Continuous (fun x : J→X ↦ crossoverBulkPositiveNeighborField x i) :=
  continuous_pi fun _ ↦ continuous_apply _

theorem continuous_crossoverBulkPhysicalPositiveTrace (a : ℂ)
    (ha : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    Continuous (crossoverBulkPhysicalPositiveTrace (k:=k) (l:=l) a) := by
  have hQ (c : Fin 9) : Continuous (fun x : J→X ↦ crossoverBulkPositiveTraceSingleReadout a x c) := by
    unfold crossoverBulkPositiveTraceSingleReadout
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i _
    exact (continuous_crossoverBilinear_eval (crossoverBulkPositiveQuadraticTraceBilin c)).comp
      ((continuous_crossoverBulkPositiveNeighborField_at i).prodMk
        (continuous_crossoverBulkPositiveNeighborField_at i))
  have hP (c d : Fin 9) (j : J) : Continuous (fun x : J→X ↦ crossoverBulkPositiveTracePairReadout a x c d j) := by
    unfold crossoverBulkPositiveTracePairReadout
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro i _
    exact (continuous_crossoverBilinear_eval (crossoverBulkPositivePairTraceBilin c d)).comp
      ((continuous_crossoverBulkPositiveNeighborField_at i).prodMk
        (continuous_crossoverBulkPositiveNeighborField_at (i+j)))
  have h (x : J→X) := crossoverBulkPhysicalPositiveTrace_eq_traceLag a ha x
  change Continuous (fun x : J→X ↦ crossoverBulkPhysicalPositiveTrace a x)
  simp only [h]
  exact (continuous_finsetSum _ fun c _ ↦ (hQ c).const_mul _).sub
    ((continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun d _ ↦
      continuous_finsetSum _ fun j _ ↦ (hP c d j).const_mul _).div_const _)

set_option maxHeartbeats 7400000 in
theorem exists_integrable_and_integral_norm_sub_crossoverBulkPhysicalPositiveTrace_le
    {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ (l : ℕ),3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (x y : Ω→J[l]→X),
      Measurable x → Measurable y →
      Integrable (fun z ↦ ∑ i,‖x z i-y z i‖^2) μ →
      Integrable (fun z ↦ ∑ i,‖x z i‖^2) μ → Integrable (fun z ↦ ∑ i,‖y z i‖^2) μ →
      let f (z : Ω) := crossoverBulkPhysicalPositiveTrace a (x z)-crossoverBulkPhysicalPositiveTrace a (y z)
      Integrable f μ ∧ (∫ z,‖f z‖ ∂μ)≤
        C*(Real.sqrt (∫ z,∑ i,‖x z i-y z i‖^2 ∂μ)*
          (Real.sqrt (∫ z,∑ i,‖x z i‖^2 ∂μ)+Real.sqrt (∫ z,∑ i,‖y z i‖^2 ∂μ))) := by
  obtain ⟨C,hC,hBound⟩ := exists_norm_sub_crossoverBulkPhysicalPositiveTrace_le (k:=k) hδ
  refine ⟨C,hC,?_⟩
  intro l hl a ha Ω iΩ μ x y hx hy hd hX hY f
  let E (u : Ω→J[l]→X) (z : Ω) := Real.sqrt (∑ i,‖u z i‖^2)
  let P (z : Ω) := E (x-y) z
  let L (z : Ω) := E x z
  let R (z : Ω) := E y z
  have hSq (u : Ω→J[l]→X) (z : Ω) : E u z^2=∑ i,‖u z i‖^2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hNorm (u : Ω→J[l]→X) (z : Ω) : ‖E u z‖=E u z :=
    Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hE (u : Ω→J[l]→X) (hu : Measurable u) (hI : Integrable (fun z ↦ ∑ i,‖u z i‖^2) μ) :
      MemLp (E u) 2 μ := by
    have hMeas : Measurable (E u) := Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hu).norm.pow_const 2)
    exact (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr (by simpa only [hSq] using hI)
  have hP : MemLp P 2 μ := hE _ (hx.sub hy) hd
  have hL : MemLp L 2 μ := hE x hx hX
  have hR : MemLp R 2 μ := hE y hy hY
  have hPL : Integrable (fun z ↦ P z*L z) μ := hP.integrable_mul hL
  have hPR : Integrable (fun z ↦ P z*R z) μ := hP.integrable_mul hR
  have hI : Integrable (fun z ↦ C*(P z*L z+P z*R z)) μ := (hPL.add hPR).const_mul _
  have hPt (z : Ω) : ‖f z‖≤C*(P z*L z+P z*R z) := by
    rw [← mul_add]
    exact hBound l hl a ha (x z) (y z)
  have hCont := continuous_crossoverBulkPhysicalPositiveTrace (k:=k) a
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hF : Measurable f := (hCont.measurable.comp hx).sub (hCont.measurable.comp hy)
  have hF₁ : Integrable f μ := hI.mono' hF.aestronglyMeasurable (.of_forall hPt)
  refine ⟨hF₁,(integral_mono hF₁.norm hI hPt).trans ?_⟩
  rw [integral_const_mul,integral_add hPL hPR]
  apply mul_le_mul_of_nonneg_left _ hC
  have h₁ := integral_mul_norm_le_sqrt_integral_sq hP hL
  have h₂ := integral_mul_norm_le_sqrt_integral_sq hP hR
  simpa only [P,L,R,hNorm,hSq,Pi.sub_apply,← mul_add] using add_le_add h₁ h₂

end NHBandPoisson
