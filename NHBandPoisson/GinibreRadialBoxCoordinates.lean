module

public import NHBandPoisson.GinibreRadialBoxFace
public import NHBandPoisson.GinibreHermitianRealVolume

/-! The real radial box is a positive-cone chart, and its complement stays away from the saddle. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable (k : ℕ)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "X" => F × F → ℝ
local notation "H" => HermitianMatrixCoordinates k

def ginibreRadialBoxChart : X ≃ᵐ H :=
  (ginibreHermitianRealVolumeEquiv k).trans (MeasurableEquiv.addRight (hermitianMatrixReadout (1:M)))

def ginibreRadialBox (a : ℝ) : Set H :=
  ginibreRadialBoxChart k '' (univ.pi (fun _ : F × F ↦ Ioc (-a) a))

theorem measurableSet_ginibreRadialBox (a : ℝ) : MeasurableSet (ginibreRadialBox k a) :=
  (ginibreRadialBoxChart k).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc))

theorem ginibreRadialBoxChart_matrix (x : X) :
    hermitianMatrixOfCoordinates (ginibreRadialBoxChart k x) =
      (1:M)+ginibreHermitianRealCoordinates x := by
  let z := ginibreHermitianRealVolumeEquiv k x
  let c := hermitianMatrixReadout (1:M)
  change hermitianMatrixOfCoordinates (z+c) = _
  have h := (hermitianMatrixOfCoordinatesLinear k).map_add z c
  change hermitianMatrixOfCoordinates (z+c) =
    hermitianMatrixOfCoordinates z+hermitianMatrixOfCoordinates c at h
  rw [h,hermitianMatrixOfCoordinates_readout _ Matrix.isHermitian_one,
    ← ginibreHermitianRealCoordinates_eq_realVolumeEquiv,add_comm]

theorem measurePreserving_ginibreRadialBoxChart (a : ℝ) :
    MeasurePreserving (ginibreRadialBoxChart k)
      (Measure.pi (fun _ : F × F ↦ (volume : Measure ℝ).restrict (Ioc (-a) a)))
      (volume.restrict (ginibreRadialBox k a)) := by
  let c := hermitianMatrixReadout (1:M)
  have hShift : MeasurePreserving (fun x : H ↦ x+c) volume volume :=
    (measurePreserving_add_right (volume : Measure (F → ℝ)) c.1).prod
      (measurePreserving_add_right (volume : Measure (FlagLowerEntry k → ℂ)) c.2)
  have h := hShift.comp (volume_preserving_ginibreHermitianRealVolumeEquiv k)
  change MeasurePreserving (ginibreRadialBoxChart k) volume volume at h
  unfold ginibreRadialBox
  rw [← Measure.restrict_pi_pi]
  exact h.restrict_image_emb (ginibreRadialBoxChart k).measurableEmbedding _

variable {k}

theorem norm_sub_one_ge_of_notMem_ginibreRadialBox {a : ℝ} (x : H)
    (hx : x ∉ ginibreRadialBox k a) :
    a ≤ ‖hermitianMatrixOfCoordinates x-(1:M)‖ := by
  let z := (ginibreRadialBoxChart k).symm x
  have hz : ginibreRadialBoxChart k z = x := (ginibreRadialBoxChart k).apply_symm_apply x
  have hBox : ¬∀ j : F × F, z j ∈ Ioc (-a) a := by
    intro h
    exact hx ⟨z, by simpa only [mem_univ_pi] using h, hz⟩
  push Not at hBox
  obtain ⟨j,hj⟩ := hBox
  have hFar : a ≤ |z j| := by
    rcases not_and_or.mp (show ¬(-a < z j ∧ z j ≤ a) from hj) with h | h
    · exact (le_abs.mpr (Or.inr (by linarith only [not_lt.mp h])))
    · exact (le_abs.mpr (Or.inl (le_of_not_ge h)))
  have hNorm : ‖(fun j : F × F ↦ (z j:ℂ))‖ ≤ ‖ginibreHermitianRealCoordinates z‖ := by
    rw [← ginibreComplexHermitianMatrix_real]
    simpa only [ginibreComplexHermitianReadout_matrix] using
      norm_ginibreComplexHermitianReadout_le (ginibreComplexHermitianMatrix (fun j ↦ (z j:ℂ)))
  rw [← hz,ginibreRadialBoxChart_matrix,add_sub_cancel_left]
  have hEntry : |z j| ≤ ‖(fun j : F × F ↦ (z j:ℂ))‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      norm_le_pi_norm (fun j : F × F ↦ (z j:ℂ)) j
  exact hFar.trans (hEntry.trans hNorm)

theorem posDef_sub_scalar_of_mem_ginibreRadialBox {a q : ℝ} (ha : 0 ≤ a)
    (hNear : (k:ℝ)*(2*a) < 1-q) (x : H) (hx : x ∈ ginibreRadialBox k a) :
    (hermitianMatrixOfCoordinates x-q • (1:M)).PosDef := by
  obtain ⟨z,hz,rfl⟩ := hx
  let B := ginibreHermitianRealCoordinates z
  let r := 1-q
  have hr : 0 < r := lt_of_le_of_lt (by positivity : 0 ≤ (k:ℝ)*(2*a)) hNear
  have hNorm : ‖B‖ ≤ 2*a := by
    have hZ : ‖(fun j : F × F ↦ (z j:ℂ))‖ ≤ a := (pi_norm_le_iff_of_nonneg ha).mpr fun j ↦ by
      have h := mem_univ_pi.mp hz j
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨h.1.le,h.2⟩
    unfold B
    rw [← ginibreComplexHermitianMatrix_real]
    exact (norm_ginibreComplexHermitianMatrix_le _).trans (mul_le_mul_of_nonneg_left hZ (by norm_num))
  let A := (1:M)+r⁻¹ • B
  have hHerm : A.IsHermitian :=
    Matrix.isHermitian_one.add ((isHermitian_ginibreHermitianRealCoordinates z).smul
      (IsSelfAdjoint.all r⁻¹))
  have hNearA : (k:ℝ)*‖A-(1:M)‖ < 1 := by
    rw [show A-(1:M)=r⁻¹ • B by unfold A; abel,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ (k:ℝ)*(r⁻¹*(2*a)) := by gcongr
      _ = ((k:ℝ)*(2*a))/r := by ring
      _ < _ := (div_lt_one hr).mpr hNear
  have hA := (posDef_of_entrywise_near_one A hHerm hNearA).smul hr
  rw [ginibreRadialBoxChart_matrix]
  have hEq : r • A = (1:M)+B-q • (1:M) := by
    unfold A
    rw [smul_add,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    change (1-q) • (1:M)+B = _
    rw [sub_smul,one_smul]
    abel
  exact hEq ▸ hA

theorem ginibreComplexBoxIntegral_eq_radialBox {n : ℕ} (e : Fin n ≃ F × F)
    (a : ℝ) (f : M → ℂ) (v : Fin n → ℂ) :
    ginibreComplexBoxIntegral (-a) a
      (fun z ↦ f ((1:M)+ginibreComplexHermitianMatrix (z ∘ e.symm))) v =
      ∫ x in ginibreRadialBox k a, f (hermitianMatrixOfCoordinates x+
        ginibreComplexHermitianMatrix (v ∘ e.symm)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-a) a)
  let E := MeasurableEquiv.piCongrLeft (fun _ : F × F ↦ ℝ) e
  let T := E.trans (ginibreRadialBoxChart k)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin n ↦ μ))
      (Measure.pi (fun _ : F × F ↦ μ)) := measurePreserving_piCongrLeft (fun _ : F × F ↦ μ) e
  have hT : MeasurePreserving T (Measure.pi (fun _ : Fin n ↦ μ)) (volume.restrict (ginibreRadialBox k a)) :=
    (measurePreserving_ginibreRadialBoxChart k a).comp hE
  rw [← hT.integral_comp' (fun x : H ↦
    f (hermitianMatrixOfCoordinates x+ginibreComplexHermitianMatrix (v ∘ e.symm)))]
  unfold ginibreComplexBoxIntegral
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    have hEy : E y = y ∘ e.symm := by
      funext j
      have h := MeasurableEquiv.piCongrLeft_apply_apply e
        (β := fun _ : F × F ↦ ℝ) y (e.symm j)
      simpa only [E,Equiv.apply_symm_apply,Function.comp_apply] using h
    change f ((1:M)+ginibreComplexHermitianMatrix (fun j ↦ (y (e.symm j):ℂ)+v (e.symm j))) =
      f (hermitianMatrixOfCoordinates (ginibreRadialBoxChart k (E y))+
        ginibreComplexHermitianMatrix (v ∘ e.symm))
    have hAdd := (ginibreComplexHermitianMatrixLinear k).map_add
      (fun j ↦ (y (e.symm j):ℂ)) (v ∘ e.symm)
    change ginibreComplexHermitianMatrix (fun j ↦ (y (e.symm j):ℂ)+v (e.symm j)) =
      ginibreComplexHermitianMatrix (fun j ↦ (y (e.symm j):ℂ))+
        ginibreComplexHermitianMatrix (v ∘ e.symm) at hAdd
    rw [hAdd,ginibreComplexHermitianMatrix_real,ginibreRadialBoxChart_matrix,hEy,add_assoc]
    rfl

end NHBandPoisson
