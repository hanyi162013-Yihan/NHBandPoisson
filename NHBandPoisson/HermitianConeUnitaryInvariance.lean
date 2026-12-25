module

public import NHBandPoisson.HermitianConeMeasure
public import NHBandPoisson.ComplexUnitaryHaar

/-! Compact unitary congruences preserve both coordinate volume and the cone measure. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ENNReal Matrix ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "U" => ComplexUnitary (Fin k)

private theorem continuous_det_hermitianMatrixCongruence :
    Continuous (fun T : M ↦ (hermitianMatrixCongruence T).det) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℝ X
  let b : Module.Basis I ℝ X := Module.Free.chooseBasis ℝ X
  let _ : Fintype I := Fintype.ofFinite I
  let F (T : M) := LinearMap.toMatrix b b (hermitianMatrixCongruence T)
  have hF : Continuous F := by
    apply continuous_matrix
    intro i j
    let B := hermitianMatrixOfCoordinates (b j)
    let L := (b.coord i).toContinuousLinearMap
    have hA : Continuous (fun T : M ↦ T * B * Tᴴ) :=
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose
    simp only [F,LinearMap.toMatrix_apply]
    change Continuous (fun T : M ↦ L (hermitianMatrixReadout (T*B*Tᴴ)))
    exact L.continuous.comp ((continuous_hermitianMatrixReadout k).comp hA)
  convert hF.matrix_det using 1
  funext T
  exact (LinearMap.det_toMatrix b _).symm

theorem abs_det_hermitianMatrixCongruence_unitary (u : U) :
    |(hermitianMatrixCongruence u.val).det|=1 := by
  let φ (v : U) := |(hermitianMatrixCongruence v.val).det|
  have hφ : Continuous φ := (continuous_det_hermitianMatrixCongruence.comp continuous_subtype_val).abs
  have hOne : φ 1=1 := by simp [φ,hermitianMatrixCongruence_one]
  have hMul (v w : U) : φ (v*w)=φ v*φ w := by
    change |(hermitianMatrixCongruence (v.val*w.val)).det|=_
    rw [hermitianMatrixCongruence_mul,LinearMap.det_comp,abs_mul]
  have hPow (v : U) (m : ℕ) : φ (v^m)=(φ v)^m := by
    induction m with
    | zero => simp only [pow_zero,hOne]
    | succ m ih => rw [pow_succ,hMul,ih,pow_succ]
  obtain ⟨b,hb⟩ := (isCompact_range hφ).bddAbove
  have hBound (v : U) : φ v≤1 := by
    by_contra! hv
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt b hv
    exact (not_lt_of_ge (hPow v m ▸ hb (mem_range_self (v^m)))) hm
  have hUnit : φ u*φ u⁻¹=1 := by rw [← hMul,mul_inv_cancel,hOne]
  have hGe : 1≤φ u := by
    rw [← hUnit]
    exact mul_le_of_le_one_right (abs_nonneg _) (hBound _)
  exact le_antisymm (hBound u) hGe

theorem volume_map_hermitianMatrixCongruence_unitary (u : U) :
    (volume : Measure X).map (hermitianMatrixCongruence u.val)=volume := by
  let L := hermitianMatrixCongruence u.val
  have hD : |L.det|=1 := abs_det_hermitianMatrixCongruence_unitary u
  have hNZ : L.det≠0 := fun h ↦ by rw [h,abs_zero] at hD; exact zero_ne_one hD
  let μ : Measure (Fin k → ℝ) := volume
  let ν : Measure (FlagLowerEntry k → ℂ) := volume
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure X).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hNZ,abs_inv,hD,inv_one,
    ENNReal.ofReal_one,one_smul]

theorem det_unitary_congruence (u : U) (A : M) : (u.val*A*u.valᴴ).det=A.det := by
  have hDetProd : u.val.det*u.valᴴ.det=1 := by
    rw [← Matrix.det_mul,complexUnitary_mul_conjTranspose,Matrix.det_one]
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hDetProd,one_mul]

theorem hermitianConeWeight_congruence_unitary (u : U) (x : X) :
    hermitianConeWeight (hermitianMatrixCongruence u.val x)=hermitianConeWeight x := by
  classical
  have hu : IsUnit u.val := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (complexUnitary_mul_conjTranspose u))
  have hPos : (u.val*hermitianMatrixOfCoordinates x*u.valᴴ).PosDef ↔
      (hermitianMatrixOfCoordinates x).PosDef := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hu.posDef_star_right_conjugate_iff
  simp only [hermitianConeWeight,hermitianMatrixOfCoordinates_congruence,hPos,det_unitary_congruence]

theorem map_hermitianConeMeasure_congruence_unitary (u : U) :
    (hermitianConeMeasure k).map (hermitianMatrixCongruence u.val)=hermitianConeMeasure k := by
  let L := hermitianMatrixCongruence u.val
  let w := hermitianConeWeight (k:=k)
  have hL : Measurable L := L.toContinuousLinearMap.continuous.measurable
  apply Measure.ext_of_lintegral
  intro f hf
  have hw : Measurable w := measurable_hermitianConeWeight _
  have hFL : Measurable (fun x ↦ f (L x)) := hf.comp hL
  rw [lintegral_map hf hL,hermitianConeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hw hFL,
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  calc
    (∫⁻ x, w x*f (L x)) = ∫⁻ x, w (L x)*f (L x) :=
      lintegral_congr (fun x ↦ by rw [show w (L x)=w x from hermitianConeWeight_congruence_unitary u x])
    _ = _ := by
      have h := lintegral_map (μ:=(volume : Measure X)) (hw.mul hf) hL
      rw [show (volume : Measure X).map L=volume from volume_map_hermitianMatrixCongruence_unitary u] at h
      exact h.symm

end NHBandPoisson
