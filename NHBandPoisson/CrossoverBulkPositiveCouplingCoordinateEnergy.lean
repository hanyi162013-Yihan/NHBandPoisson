module

public import NHBandPoisson.CrossoverSourcePositiveCouplingEnergy
public import NHBandPoisson.CrossoverBulkPositivePolarization

/-! The hierarchical positive-frame coupling controls the coordinate
energy and its approximation error on three-site stencils. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Fin.CommRing Fin.IntCast ENNReal

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Pair[" l "]" => (Fin l→X)×(Fin (l+1)→X)

set_option maxHeartbeats 4200000 in
theorem exists_crossoverBulkPositiveCoupling_coordinateEnergy {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ A B : ℝ,0≤A ∧ 0≤B ∧ ∀ (l : ℕ),1≤l → ∀ {q W : ℝ},0≤q → q≤1-δ → 0<W →
      let μ := crossoverHierarchicalFrameCoupling l q W (k+1)
      let L (z : Pair[l]) := ginibreFrameCloseCoordinates z.1
      let R (z : Pair[l]) := z.2
      let e (z : Pair[l]) := ∑ i,‖L z i-R z i‖^2
      let f (z : Pair[l]) := ∑ i,‖L z i‖^2
      let g (z : Pair[l]) := ∑ i,‖R z i‖^2
      (Integrable e μ ∧ (∫ z,e z ∂μ)≤A/W) ∧
      (Integrable f μ ∧ Integrable g μ ∧ (∫ z,f z ∂μ)+(∫ z,g z ∂μ)≤B*((l+1:ℕ):ℝ)/W) := by
  obtain ⟨C,hC,hLoss⟩ := exists_lintegral_crossoverHierarchicalFrameCouplingError_le hδ hδ₁ (k+1)
  obtain ⟨D,hD,hMom⟩ := exists_integral_crossoverCoupledFramePairPow_le hδ hδ₁ (k+1) 2 (by decide)
  let A₀ := (4:ℝ≥0∞)*C
  have hA₀ : A₀≠⊤ := ENNReal.mul_ne_top (by simp) hC
  refine ⟨A₀.toReal,D,ENNReal.toReal_nonneg,hD,?_⟩
  intro l hl q W hq hBulk hW μ L R e f g
  let s := Real.sqrt W
  have hs : 0<s := Real.sqrt_pos.mpr hW
  have hL (i : Fin (l+1)) : Measurable (fun z : Pair[l] ↦ L z i) :=
    ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst
  have hR (i : Fin (l+1)) : Measurable (fun z : Pair[l] ↦ R z i) :=
    (measurable_pi_apply i).comp measurable_snd
  let e₀ (z : Pair[l]) := ∑ i,‖s • (L z i-R z i)‖^2
  have he₀ (z : Pair[l]) : e₀ z=W*e z := by
    simp only [e₀,e,norm_smul,Real.norm_of_nonneg hs.le,mul_pow,s,Real.sq_sqrt hW.le,Finset.mul_sum]
  have hMeas : Measurable e₀ :=
    Finset.measurable_fun_sum _ fun i _ ↦ ((hL i).sub (hR i)).const_smul s |>.norm.pow_const 2
  have hPoint (z : Pair[l]) : e₀ z≤4*crossoverFrameCouplingError s z := by
    unfold e₀ crossoverFrameCouplingError
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [crossoverFrameCouplingSiteError,L,R,show (2:ℝ)^2=4 by norm_num] using
      norm_crossoverFrameSite_pow_le (L z i-R z i) s (by decide : 0<2)
  have hErr : (∫⁻ z,ENNReal.ofReal (e₀ z) ∂μ)≤A₀ := by
    calc
      _ ≤ ∫⁻ z,4*ENNReal.ofReal (crossoverFrameCouplingError s z) ∂μ := by
        apply lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (hPoint z)
      _ ≤ A₀ := by
        rw [lintegral_const_mul _ (measurable_crossoverFrameCouplingError s).ennreal_ofReal]
        exact mul_le_mul' le_rfl (hLoss l hq hBulk hW)
  have heI := integrable_nonneg_le_toReal_of_lintegral_ofReal_le hMeas
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA₀ hErr
  have heScale (z : Pair[l]) : e z=W⁻¹*e₀ z := by rw [he₀,← mul_assoc,inv_mul_cancel₀ hW.ne',one_mul]
  refine ⟨?_,?_⟩
  · refine ⟨(heI.1.const_mul W⁻¹).congr (ae_of_all _ fun z ↦ (heScale z).symm),?_⟩
    simp only [heScale,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left heI.2 (inv_nonneg.mpr hW.le)).trans_eq (by ring)
  · have hM (i : Fin (l+1)) :
        Integrable (fun z : Pair[l] ↦ ‖L z i‖^2) μ ∧ Integrable (fun z : Pair[l] ↦ ‖R z i‖^2) μ ∧
          (∫ z,‖L z i‖^2 ∂μ)+(∫ z,‖R z i‖^2 ∂μ)≤D/W := by
      have hScale (x : X) : ‖s • (x,x)‖^2=W*‖x‖^2 := by
        simp only [Prod.norm_def,max_self,norm_smul,
          Real.norm_of_nonneg hs.le,mul_pow,s,Real.sq_sqrt hW.le]
      have hScale' (x : X) : ‖x‖^2=W⁻¹*‖s • (x,x)‖^2 := by
        rw [hScale,← mul_assoc,inv_mul_cancel₀ hW.ne',one_mul]
      have h := hMom hl hq hBulk hW i i
      change Integrable (fun z : Pair[l] ↦ ‖s • (L z i,L z i)‖^2) μ ∧
        Integrable (fun z : Pair[l] ↦ ‖s • (R z i,R z i)‖^2) μ ∧
        (∫ z,‖s • (L z i,L z i)‖^2 ∂μ)+(∫ z,‖s • (R z i,R z i)‖^2 ∂μ)≤D at h
      simp only [hScale',integral_const_mul]
      refine ⟨h.1.const_mul _,h.2.1.const_mul _,?_⟩
      rw [← mul_add,div_eq_mul_inv,mul_comm D]
      exact mul_le_mul_of_nonneg_left h.2.2 (inv_nonneg.mpr hW.le)
    refine ⟨integrable_finsetSum _ fun i _ ↦ (hM i).1,
      integrable_finsetSum _ fun i _ ↦ (hM i).2.1,?_⟩
    unfold f g
    rw [integral_finsetSum _ (fun i _ ↦ (hM i).1),integral_finsetSum _ (fun i _ ↦ (hM i).2.1),
      ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun i _ ↦ (hM i).2.2).trans_eq (by simp; ring)

theorem sum_sq_norm_crossoverBulkPositiveNeighborField_le (x : J→X) :
    (∑ i,‖crossoverBulkPositiveNeighborField x i‖^2)≤3*∑ i,‖x i‖^2 := by
  have hPoint (i : J) : ‖crossoverBulkPositiveNeighborField x i‖^2≤
      ∑ s : Fin 3,‖x (i+Int.cast (crossoverBulkTraceStencilOffset s))‖^2 := by
    let A₀ := ∑ s : Fin 3,‖x (i+Int.cast (crossoverBulkTraceStencilOffset s))‖^2
    have hA : 0≤A₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change ‖crossoverBulkPositiveNeighborField x i‖^2≤A₀
    rw [← Real.sq_sqrt hA]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro s
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hA]
    exact Finset.single_le_sum (f:=fun s : Fin 3 ↦ ‖x (i+Int.cast (crossoverBulkTraceStencilOffset s))‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  refine (Finset.sum_le_sum fun i _ ↦ hPoint i).trans_eq ?_
  rw [Finset.sum_comm]
  have hReindex (s : Fin 3) :
      (∑ i : J,‖x (i+Int.cast (crossoverBulkTraceStencilOffset s))‖^2)=∑ i,‖x i‖^2 :=
    Equiv.sum_comp (Equiv.addRight (Int.cast (crossoverBulkTraceStencilOffset s))) (fun i ↦ ‖x i‖^2)
  simp only [hReindex,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem measurable_crossoverBulkPositiveNeighborField {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω→J→X} (hx : Measurable x) :
    Measurable (fun z ↦ crossoverBulkPositiveNeighborField (x z)) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun s ↦
    (measurable_pi_apply (i+Int.cast (crossoverBulkTraceStencilOffset s))).comp hx

theorem integrable_and_integral_neighborField_energy_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω→J→X) (hx : Measurable x)
    (hI : Integrable (fun z ↦ ∑ i,‖x z i‖^2) μ) :
    Integrable (fun z ↦ ∑ i,‖crossoverBulkPositiveNeighborField (x z) i‖^2) μ ∧
      (∫ z,∑ i,‖crossoverBulkPositiveNeighborField (x z) i‖^2 ∂μ)≤3*(∫ z,∑ i,‖x z i‖^2 ∂μ) := by
  let f (z : Ω) := ∑ i,‖crossoverBulkPositiveNeighborField (x z) i‖^2
  have hf : Measurable f := Finset.measurable_sum _ fun i _ ↦
    (((measurable_pi_apply i).comp (measurable_crossoverBulkPositiveNeighborField hx)).norm.pow_const 2)
  have hBound (z : Ω) := sum_sq_norm_crossoverBulkPositiveNeighborField_le (x z)
  have hF : Integrable f μ := (hI.const_mul 3).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hBound z)
  refine ⟨hF,(integral_mono hF (hI.const_mul 3) hBound).trans_eq ?_⟩
  rw [integral_const_mul]

end NHBandPoisson
