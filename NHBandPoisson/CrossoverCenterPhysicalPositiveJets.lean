module

public import NHBandPoisson.CrossoverCenterFrameCovarianceJet
public import NHBandPoisson.CrossoverCenterPositiveClosedLinear
public import NHBandPoisson.GinibreFrameTriangularQuadratic

/-! The local positive jets specialize to the actual triangular frame
increments. The closed frame product cancels their extensive first trace. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "B" => Matrix (Fin (k+1)⊕Fin (k+1)) (Fin (k+1)⊕Fin (k+1)) ℂ
local notation "J" => Fin (l+1)
local notation "P" => Matrix (Fin (k+1)×Fin (k+1)) (Fin (k+1)×Fin (k+1)) ℂ

def crossoverCenterPhysicalPositiveLocalLinear (x y : X) : B :=
  crossoverCenterPositiveCovarianceLinear (-ginibreFrameLinearPart x) (ginibreFrameLinearPart y)

def crossoverCenterPhysicalPositiveLocalQuadratic (x y : X) : B :=
  crossoverCenterPositiveCovarianceQuadratic (-ginibreFrameLinearPart x)
    ((ginibreFrameLinearPart x)^2-ginibreFrameQuadraticPart x)
    (ginibreFrameLinearPart y) (ginibreFrameQuadraticPart y)

def crossoverPhysicalPositiveThetaLinear (x y : X) : M×M :=
  crossoverPositiveThetaLinear (-ginibreFrameLinearPart x) (ginibreFrameLinearPart y)

def crossoverPhysicalPositiveThetaQuadratic (x y : X) : M×M :=
  crossoverPositiveThetaQuadratic (-ginibreFrameLinearPart x)
    ((ginibreFrameLinearPart x)^2-ginibreFrameQuadraticPart x)
    (ginibreFrameLinearPart y) (ginibreFrameQuadraticPart y)

set_option maxHeartbeats 5500000 in
theorem exists_crossoverPhysicalPositiveCoefficients_control (k : ℕ) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ (x y : HermitianMatrixCoordinates (k+1)) {r : ℝ}, 0≤r → r≤δ →
      ginibreFrameCoordinateSize x≤r → ginibreFrameCoordinateSize y≤r →
      let g := (ginibreFrameTriangular x)⁻¹
      let h := ginibreFrameTriangular y
      let K := ginibreLocalSpecialEdgeCovariance g h
      let L := crossoverCenterPhysicalPositiveLocalLinear x y
      let Q := crossoverCenterPhysicalPositiveLocalQuadratic x y
      GinibreQuadraticMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₁₁ Q.toBlocks₁₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₁₂ Q.toBlocks₁₂ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₂₁ Q.toBlocks₂₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₂₂ Q.toBlocks₂₂ ∧
      GinibreQuadraticMatrixControl r C (ginibreLocalSpecialThetaLeft g h)
        ((1/3:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        (crossoverPhysicalPositiveThetaLinear x y).1 (crossoverPhysicalPositiveThetaQuadratic x y).1 ∧
      GinibreQuadraticMatrixControl r C (ginibreLocalSpecialThetaRight g h)
        ((-1/3:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        (crossoverPhysicalPositiveThetaLinear x y).2 (crossoverPhysicalPositiveThetaQuadratic x y).2 := by
  let C₀ : ℝ := 1+2600+9*2600^2+54*2600^3
  obtain ⟨C,d,hC,hd,hCov⟩ := exists_ginibreLocalSpecialCoefficients_quadratic_control (F:=Fin (k+1)) C₀ (by norm_num [C₀])
  refine ⟨C,min d (1/15600),hC,lt_min hd (by norm_num),?_⟩
  intro x y r hr hδ hx hy
  have hr₁ : r≤1/15600 := hδ.trans (min_le_right _ _)
  have hg := ginibreFrameTriangular_inverse_quadratic x hr hr₁ hx
  have hh := ginibreFrameTriangular_quadratic_of_size y hr (hr₁.trans (by norm_num)) hy
  exact hCov _ _ _ _ _ _ hr (hδ.trans (min_le_left _ _)) hg
    (hh.weaken hr (by norm_num [C₀]))

set_option maxHeartbeats 5500000 in
theorem exists_crossoverCenterPhysicalPositiveCovariance_control (k : ℕ) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ ∀ (x y : HermitianMatrixCoordinates (k+1)) {r : ℝ}, 0≤r → r≤δ →
      ginibreFrameCoordinateSize x≤r → ginibreFrameCoordinateSize y≤r →
      let g := (ginibreFrameTriangular x)⁻¹
      let h := ginibreFrameTriangular y
      let K := ginibreLocalSpecialEdgeCovariance g h
      let L := crossoverCenterPhysicalPositiveLocalLinear x y
      let Q := crossoverCenterPhysicalPositiveLocalQuadratic x y
      GinibreQuadraticMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₁₁ Q.toBlocks₁₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₁₂ Q.toBlocks₁₂ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₂₁ Q.toBlocks₂₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
        L.toBlocks₂₂ Q.toBlocks₂₂ := by
  obtain ⟨C,δ,hC,hδ,H⟩ := exists_crossoverPhysicalPositiveCoefficients_control k
  refine ⟨C,δ,hC,hδ,?_⟩
  intro x y r hr hs hx hy
  obtain ⟨h11,h12,h21,h22,_,_⟩ := H x y hr hs hx hy
  exact ⟨h11,h12,h21,h22⟩

theorem sum_trace_ginibreFrameLinearPart_eq_zero_of_closed (x : J→X)
    (hClosed : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1) :
    (∑ i : J,(ginibreFrameLinearPart (x i)).trace)=0 := by
  let d : Mˣ→*ℂ := Matrix.detMonoidHom.comp (Units.coeHom M)
  let a (i : J) := ∑ s : Fin (k+1), (x i).1 s/2
  have hD (i : J) : d (ginibreFrameTriangularUnit (x i))=(Real.exp (a i):ℂ) := by
    change ((ginibreFrameTriangularUnit (x i)).val).det=_
    rw [ginibreFrameTriangularUnit_val,Matrix.det_of_isLowerTriangular _ (ginibreFrameTriangular_lower _)]
    simp only [ginibreFrameTriangular_diag,← Complex.ofReal_prod,← Real.exp_sum,a]
  have h := congrArg d hClosed
  rw [ginibreOrderedFinProduct,map_list_prod,List.map_ofFn,List.prod_ofFn,map_one] at h
  simp only [Function.comp_apply,hD,← Complex.ofReal_prod,← Real.exp_sum,← Complex.ofReal_one] at h
  have hZero : ∑ i : J,a i=0 := Real.exp_injective (by simpa only [Real.exp_zero] using Complex.ofReal_injective h)
  have hT (i : J) : (ginibreFrameLinearPart (x i)).trace=(a i:ℂ) := by
    rw [ginibreFrameLinearPart,Matrix.trace_add,Matrix.trace_diagonal]
    have hSh : (ginibreFrameShear (x i)).trace=0 := by
      simp only [Matrix.trace,Matrix.diag,ginibreFrameShear_diag,Finset.sum_const_zero]
    rw [hSh,zero_add,← Complex.ofReal_sum]
  simp only [hT,← Complex.ofReal_sum,hZero,Complex.ofReal_zero]

theorem trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_closed_triangular
    (x : J→X) (hClosed : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    (K⁻¹*crossoverCenterPositiveMatrixLinear (ginibreFrameLinearPart ∘ x)).trace=0 :=
  trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_sum_trace_zero _
    (sum_trace_ginibreFrameLinearPart_eq_zero_of_closed x hClosed)

end NHBandPoisson
