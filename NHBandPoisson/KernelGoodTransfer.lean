module

public import NHBandPoisson.KernelTableTransferSlopes
public import NHBandPoisson.KernelTransferPerturbation
public import NHBandPoisson.KernelLocalEnvelope

/-! Uniform entrywise bounds for near-reference transfer factors. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

theorem abs_kernelReferenceGenerator_le_one {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (i j : Fin 2) : |kernelReferenceGenerator q i j| ≤ 1 := by
  have ht : 0 ≤ q/(1-q) := div_nonneg hq (by linarith)
  fin_cases i <;> fin_cases j
  · norm_num [kernelReferenceGenerator]
  · change |q/(1-q)/(2*((1+2*(q/(1-q)))/3))| ≤ 1
    have hD : 0 < 2*((1+2*(q/(1-q)))/3) := by positivity
    rw [abs_of_nonneg (div_nonneg ht hD.le),div_le_iff₀ hD,one_mul]
    linarith only [ht]
  · norm_num [kernelReferenceGenerator]
  · norm_num [kernelReferenceGenerator]

noncomputable def kernelGoodTransferUpper (δ : ℝ) : ℝ := 2*Real.exp 2*(1+6/δ)

theorem kernelGoodTransferUpper_pos {δ : ℝ} (hδ : 0 < δ) : 0 < kernelGoodTransferUpper δ := by
  unfold kernelGoodTransferUpper
  positivity

theorem kernelInteriorTransfer_nearReference_upper {δ q η bp bm x y : ℝ} {W A : ℕ}
    (hδ : 0 < δ) (hq : 0 ≤ q) (hq' : q ≤ 1-δ)
    (hη : η≤min 1 (δ/2)) (hA : |((A : ℝ)/W)-(1-q)|≤η)
    (hp : |bp-(1-q)/3|≤η) (hm : |bm-(1-q)/3|≤η)
    (_hp' : 0 ≤ bp) (_hm' : 0 ≤ bm) (hx : |x|≤η) (hy : |y|≤η) (i j : Fin 2) :
    kernelInteriorTransfer q ((A : ℝ)/W) bp bm x y i j ≤ kernelGoodTransferUpper δ := by
  have hA' : δ/2 ≤ (A : ℝ)/W := by
    have h := (abs_le.mp hA).1
    linarith only [h,min_le_right 1 (δ/2),hη,hq']
  have hβ : 3*(W : ℝ)/A ≤ 6/δ := by
    have hAp : 0 < (A : ℝ)/W := (by positivity : 0 < δ/2).trans_le hA'
    have hB : 3/((A : ℝ)/W) = 3*(W : ℝ)/A := by rw [div_div_eq_mul_div]
    rw [← hB,div_le_div_iff₀ hAp hδ]
    linarith only [hA']
  have hη' : η≤1 := hη.trans (min_le_left ..)
  have hp2 : bp≤2 := by linarith only [(abs_le.mp hp).2,hη',hq]
  have hm2 : bm≤2 := by linarith only [(abs_le.mp hm).2,hη',hq]
  let E := kernelIncomingSlots i ∪ kernelOutgoingSlots j
  have hE : (1 : Fin 3) ∉ E := by simp [E,one_notMem_kernelIncomingSlots,one_notMem_kernelOutgoingSlots]
  have hLoc := (maskedReferenceLocalMinor_envelope Finset.univ E (Finset.mem_univ _) hE 1
    x y (3*(W : ℝ)/A) q (by norm_num) (hx.trans hη') (hy.trans hη') (by positivity)
      hq (by linarith only [hδ,hq'])).2
  rw [kernelInteriorTransfer_eq_local]
  unfold kernelGoodTransferUpper
  rw [mul_assoc]
  have hb : (if j=0 then bp else bm)≤2 := by split <;> assumption
  have hLoc' : maskedReferenceLocalMinor Finset.univ x y (3*(W : ℝ)/A) q E ≤
      Real.exp 2*(1+6/δ) := by
    apply hLoc.trans
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith only [hβ]) (Real.exp_pos _).le
  exact mul_le_mul hb hLoc' (maskedReferenceLocalMinor_pos _ (Finset.mem_univ _) _ _ (by positivity) hq hE).le
    (by norm_num)

/-- A factor is good if its entries admit fixed two-sided bounds and its
variation has the specified small commutator error. -/
noncomputable def kernelGoodTransferFactor (δ q ε : ℝ) (r : TransferFactor (Fin 2)) : Bool := by
  classical
  exact decide (∀ i j,
    δ/18≤r.matrix i j ∧ r.matrix i j≤kernelGoodTransferUpper δ ∧
      |(r.derivative-transferCommutator (kernelReferenceGenerator q) r.matrix) i j|≤ε*r.matrix i j)

theorem kernelGoodTransferFactor_spec {δ q ε : ℝ} {r : TransferFactor (Fin 2)} :
    kernelGoodTransferFactor δ q ε r = true ↔ ∀ i j,
      δ/18≤r.matrix i j ∧ r.matrix i j≤kernelGoodTransferUpper δ ∧
        |(r.derivative-transferCommutator (kernelReferenceGenerator q) r.matrix) i j|≤ε*r.matrix i j := by
  simp [kernelGoodTransferFactor]

theorem kernelGoodTransferFactor_compare {δ q ε : ℝ} {r : TransferFactor (Fin 2)}
    (hδ : 0 < δ) (hr : kernelGoodTransferFactor δ q ε r) (i j k : Fin 2) :
    r.matrix k j ≤ (kernelGoodTransferUpper δ/(δ/18))*r.matrix i j ∧
      r.matrix i k ≤ (kernelGoodTransferUpper δ/(δ/18))*r.matrix i j := by
  have hp : 0 < δ/18 := by positivity
  have h := kernelGoodTransferFactor_spec.mp hr
  have hC := (div_mul_cancel₀ (kernelGoodTransferUpper δ) hp.ne').symm
  have hC' : kernelGoodTransferUpper δ ≤ (kernelGoodTransferUpper δ/(δ/18))*r.matrix i j := by
    calc
      _ = _ := hC
      _ ≤ _ := mul_le_mul_of_nonneg_left (h i j).1
        (div_nonneg (kernelGoodTransferUpper_pos hδ).le hp.le)
  exact ⟨(h k j).2.1.trans hC',(h i k).2.1.trans hC'⟩

theorem kernelGoodTransferFactor_of_near {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ≤1) (hε : 0 < ε) :
    ∃ η > 0, η ≤ min 1 (δ/2) ∧
      ∀ (W A : ℕ) (q bp bm x y : ℝ), 0 ≤ q → q ≤ 1-δ →
        |((A : ℝ)/W)-(1-q)|≤η → |bp-(1-q)/3|≤η → |bm-(1-q)/3|≤η →
        0 ≤ bp → 0 ≤ bm → |x|≤η → |y|≤η →
        kernelGoodTransferFactor δ q ε
          ⟨kernelInteriorTransfer q ((A : ℝ)/W) bp bm x y,
            kernelInteriorDirectional q ((A : ℝ)/W) bp bm x y,ε⟩ := by
  obtain ⟨η₀,hη₀,hNear⟩ := kernelInteriorTransfer_nearReference hδ hδ' hε
  let η := min η₀ (min 1 (δ/2))
  have hη₁ : η≤η₀ := min_le_left _ _
  have hη₂ : η≤ min 1 (δ/2) := min_le_right _ _
  refine ⟨η,by unfold η; positivity,hη₂,?_⟩
  intro W A q bp bm x y hq hq' hA hp hm hp' hm' hx hy
  apply kernelGoodTransferFactor_spec.mpr
  intro i j
  have hN := hNear q ((A : ℝ)/W) bp bm x y hq hq' (hA.trans hη₁) (hp.trans hη₁) (hm.trans hη₁)
    (hx.trans hη₁) (hy.trans hη₁) i j
  exact ⟨hN.1,kernelInteriorTransfer_nearReference_upper hδ hq hq' hη₂ hA hp hm hp' hm' hx hy i j,hN.2⟩

end NHBandPoisson
