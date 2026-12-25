module

public import NHBandPoisson.SchurFlagHaarAverage
public import NHBandPoisson.SchurFlagDensityCoarea

/-! The Haar probability measure in the normalized affine flag coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise NNReal ENNReal

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "V" => Matrix R (Fin k) ℂ
local notation "E" => SchurFlagChartCoordinates k m

abbrev SchurFlagFrameCoords (k m : ℕ) := (FlagLowerEntry k ⊕ (Fin k × Fin m)) → ℂ

def schurFlagFrameCoords (x : E) : SchurFlagFrameCoords k m :=
  x ∘ Sum.inl

def schurFlagHaarReadout (X : V) : SchurFlagFrameCoords k m := by
  classical
  exact if X ∈ schurFlagGaussianFrameRange k m then
    schurFlagFrameCoords (flagBasisChartCoordinates X) else 0

theorem measurable_flagBasisNormalizer : Measurable (flagBasisNormalizer (k := k) (m := m)) := by
  apply Measurable.of_eval_matrix
  intro i j
  by_cases h : i ≤ j
  · change Measurable (fun X : V ↦ if h' : i ≤ j then
      ((flagLeadingMinor X j)⁻¹ *ᵥ Pi.single (Fin.last j.val) 1) ⟨i.val,Nat.lt_succ_of_le h'⟩ else 0)
    simp only [dite_eq_left h]
    have hc : Continuous (fun A : Matrix (Fin (j.val+1)) (Fin (j.val+1)) ℂ ↦
        (A *ᵥ Pi.single (Fin.last j.val) (1 : ℂ)) ⟨i.val,Nat.lt_succ_of_le h⟩) :=
      (continuous_apply (⟨i.val,Nat.lt_succ_of_le h⟩ : Fin (j.val+1))).comp
        (continuous_id.matrix_mulVec continuous_const)
    exact hc.measurable.comp (measurable_complexMatrixInverse.comp
      ((continuous_id.matrix_submatrix (Sum.inl ∘ flagPrefixIndex j) (flagPrefixIndex j)).measurable))
  · simp only [flagBasisNormalizer,Matrix.of_apply,dite_eq_right h]
    exact measurable_const

theorem measurable_flagBasisChartCoordinates : Measurable (flagBasisChartCoordinates (k := k) (m := m)) := by
  let N (X : V) := X * flagBasisNormalizer X
  have hN : Measurable N := by
    apply Measurable.of_eval_matrix
    intro i j
    have hh : Measurable (fun X : V ↦ ∑ l : Fin k, X i l * flagBasisNormalizer X l j) := by
      apply Finset.measurable_fun_sum
      intro l _
      have hX : Measurable (fun X : V ↦ X i l) := measurable_id.eval_matrix
      have hY : Measurable (fun X : V ↦ flagBasisNormalizer X l j) := measurable_flagBasisNormalizer.eval_matrix
      exact hX.mul hY
    exact hh
  apply Measurable.of_eval
  intro i
  rcases i with (i|i)|i
  · change Measurable (fun X : V ↦ N X (Sum.inl i.2.val) i.1 - (1 : Matrix (Fin k) (Fin k) ℂ) i.2.val i.1)
    exact hN.eval_matrix.sub measurable_const
  · change Measurable (fun X : V ↦ N X (Sum.inr i.2) i.1)
    exact hN.eval_matrix
  · change Measurable (fun X : V ↦ N X (Sum.inl i.2.val) i.1 - (1 : Matrix (Fin k) (Fin k) ℂ) i.2.val i.1)
    exact hN.eval_matrix.sub measurable_const

theorem measurable_schurFlagFrameCoords : Measurable (schurFlagFrameCoords (k := k) (m := m)) :=
  Measurable.of_eval (fun i ↦ measurable_pi_apply (Sum.inl i))

theorem measurable_schurFlagHaarReadout : Measurable (schurFlagHaarReadout (k := k) (m := m)) := by
  classical
  unfold schurFlagHaarReadout
  exact (measurable_schurFlagFrameCoords.comp measurable_flagBasisChartCoordinates).ite
    measurableSet_schurFlagGaussianFrameRange measurable_const

theorem schurFlagGaussianFrameRange_mul_iff (X : V) (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0) :
    X * T ∈ schurFlagGaussianFrameRange k m ↔ X ∈ schurFlagGaussianFrameRange k m := by
  change (∀ j, (flagLeadingMinor (X*T) j).det ≠ 0) ↔ (∀ j, (flagLeadingMinor X j).det ≠ 0)
  have hD (j : Fin k) : (T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).det ≠ 0 := by
    have hTr : (T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)).IsUpperTriangular :=
      fun _ _ h ↦ hT h
    exact hTr.det_ne_zero_iff.mpr (fun a ↦ hT.det_ne_zero_iff.mp hDet (flagPrefixIndex j a))
  simp only [flagLeadingMinor_mul X T hT,Matrix.det_mul,mul_ne_zero_iff]
  exact ⟨fun h j ↦ (h j).1,fun h j ↦ ⟨h j,hD j⟩⟩

theorem schurFlagHaarReadout_mul (X : V) (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) (hDet : T.det ≠ 0) :
    schurFlagHaarReadout (X*T) = schurFlagHaarReadout X := by
  classical
  unfold schurFlagHaarReadout
  have he := schurFlagGaussianFrameRange_mul_iff X T hT hDet
  by_cases h : X ∈ schurFlagGaussianFrameRange k m
  · simp only [ite_eq_left h,ite_eq_left (he.mpr h)]
    unfold flagBasisChartCoordinates
    rw [flagBasisNormalizer_mul_eq_of_upperTriangular X h T hT hDet]
  · simp only [ite_eq_right h,ite_eq_right (fun h' ↦ h (he.mp h'))]

theorem schurFlagHaarReadout_gaussianFrame (x : E) (hx : x ∈ schurFlagGaussianFrameDomain k m) :
    schurFlagHaarReadout (schurFlagGaussianFrame x) = schurFlagFrameCoords x := by
  have hF : schurFlagLocalFrame x ∈ schurFlagGaussianFrameRange k m := by
    intro j
    rw [det_flagLeadingMinor_schurFlagLocalFrame]
    exact one_ne_zero
  rw [schurFlagGaussianFrame,schurFlagHaarReadout_mul _ _ (schurFlagUpperDirection_isUpperTriangular x) hx]
  unfold schurFlagHaarReadout
  rw [ite_eq_left hF]
  unfold flagBasisChartCoordinates
  rw [flagBasisNormalizer_schurFlagLocalFrame,Matrix.mul_one]
  funext i
  rcases i with i|i
  · change ((1 + schurFlagLowerDirection k m x) - 1) i.2.val i.1 = x (.inl (.inl i))
    rw [add_comm,add_sub_cancel_right,schurFlagLowerDirection_apply_lower]
  · exact schurFlagComplementDirection_apply x i.2 i.1

def schurFlagHaarChartLaw (k m : ℕ) : Measure (SchurFlagFrameCoords k m) :=
  (complexUnitaryHaar (Fin k ⊕ Fin m)).map
    (schurFlagHaarReadout ∘ schurFlagUnitaryColumns)

theorem map_gaussianColumns_schurFlagHaarReadout {σ : ℝ≥0} (hσ : σ ≠ 0) :
    (circularGaussianRowArrayLaw R (Fin k) σ).map schurFlagHaarReadout = schurFlagHaarChartLaw k m := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hH : Measurable (schurFlagHaarReadout (k := k) (m := m) ∘ schurFlagUnitaryColumns) :=
    measurable_schurFlagHaarReadout.comp (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  rw [schurFlagHaarChartLaw,lintegral_map hf measurable_schurFlagHaarReadout,lintegral_map hf hH]
  exact lintegral_gaussianColumns_eq_haarFlag hσ _ (hf.comp measurable_schurFlagHaarReadout)
    (fun X T hT hDet ↦ congrArg f (schurFlagHaarReadout_mul X T hT hDet))

end NHBandPoisson
