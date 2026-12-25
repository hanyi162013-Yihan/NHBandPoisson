module

public import NHBandPoisson.CrossoverFrameCubicShearRows
public import NHBandPoisson.CrossoverSourceGaussianArcLimit
public import NHBandPoisson.CrossoverUnrestrictedFrameFilterLaw

/-! The real orthonormal coordinates of the positive Gaussian frame
give precisely the Hermitian Frobenius basis used for source averages. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "P[" k "]" => (Fin k × Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverSourceHermitianComponentOfPair {k : ℕ} (p : P[k]) : K[k] :=
  if h₀ : p.1 = p.2 then .inl p.1
  else if h : p.1 < p.2 then .inr (.inl ⟨p.1, p.2, h⟩)
  else .inr (.inr ⟨p.2, p.1, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h₀)⟩)

def crossoverSourceHermitianComponentEquiv (k : ℕ) : K[k] ≃ P[k] where
  toFun := crossoverFrameComplexComponentEdge
  invFun := crossoverSourceHermitianComponentOfPair
  left_inv := by
    intro c
    rcases c with i | (p | p)
    · simp [crossoverFrameComplexComponentEdge, crossoverSourceHermitianComponentOfPair]
    · simp [crossoverFrameComplexComponentEdge, crossoverSourceHermitianComponentOfPair,
        p.2.property.ne, p.2.property]
    · simp [crossoverFrameComplexComponentEdge, crossoverSourceHermitianComponentOfPair,
        p.2.property.ne', not_lt_of_ge p.2.property.le]
  right_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · simp [crossoverSourceHermitianComponentOfPair, crossoverFrameComplexComponentEdge, h.ne, h]
    · simp [crossoverSourceHermitianComponentOfPair, crossoverFrameComplexComponentEdge]
    · simp [crossoverSourceHermitianComponentOfPair, crossoverFrameComplexComponentEdge, h.ne', not_lt_of_ge h.le]

theorem hermitianMatrixOfCoordinates_tangent_eq_crossoverCompactFrobeniusCoordinates
    {k : ℕ} (x : P[k] → ℝ) :
    hermitianMatrixOfCoordinates (ginibreHermitianTangentOfComponents
      (x ∘ crossoverSourceHermitianComponentEquiv k)) = crossoverCompactFrobeniusCoordinates k x := by
  rw [crossoverCompactFrobeniusCoordinates_apply, ginibreHermitianRealCoordinates]
  apply congrArg hermitianMatrixOfCoordinates
  apply Prod.ext
  · funext i
    simp [ginibreHermitianTangentOfComponents, crossoverSourceHermitianComponentEquiv,
      crossoverFrameComplexComponentEdge, crossoverCompactFrobeniusWeight]
  · funext p
    have h : (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ * Real.sqrt 2 := by
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hs]
    apply Complex.ext <;>
    simp [ginibreHermitianTangentOfComponents, crossoverSourceHermitianComponentEquiv,
      crossoverFrameComplexComponentEdge, crossoverCompactFrobeniusWeight, p.2.property.ne,
      p.2.property.ne', Complex.mul_re, Complex.mul_im, div_eq_mul_inv, mul_comm, h]

set_option maxHeartbeats 4500000 in
theorem map_crossoverSource_standardizedUnrestrictedFrame_eq_FrobeniusFilter
    {k n : ℕ} {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : q ≤ 1 - δ) (hW : 0 < W) (hL : 2 ≤ n + 1) :
    let L := n + 1
    let A (z : (Fin n → HermitianMatrixCoordinates (k + 1)) ×
      (Fin L → HermitianMatrixCoordinates (k + 1))) (i : Fin L) :=
        hermitianMatrixOfCoordinates (Real.sqrt W • z.2 i)
    (crossoverHierarchicalFrameCoupling n q W (k + 1)).map A =
      (Measure.pi (fun _ : Fin L × P[k + 1] ↦ gaussianReal 0 1)).map
        (crossoverSourceFilteredHermitian (Finset.range L) (crossoverScalarARWeight q L)) := by
  intro L A
  let G := crossoverFilteredFrameField (k := k) (L := L) (Finset.range L) (crossoverScalarARWeight q L)
  let H (y : Fin L → HermitianMatrixCoordinates (k+1)) (i : Fin L) := hermitianMatrixOfCoordinates (y i)
  have hH : Measurable H := measurable_pi_iff.mpr fun i ↦
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp (measurable_pi_apply i)
  let s (y : Fin L → HermitianMatrixCoordinates (k + 1)) := Real.sqrt W • y
  have hs : Measurable s := (continuous_const_smul _).measurable
  have hLaw := map_standardized_crossoverUnrestrictedFrame_eq_fullFilter (k := k) hq hδ hδ' hBulk hW hL
  change (crossoverHierarchicalFrameCoupling n q W (k+1)).map (H ∘ s ∘ Prod.snd) = _
  rw [← Measure.map_map hH (hs.comp measurable_snd), ← Measure.map_map hs measurable_snd, hLaw]
  let e := Equiv.prodCongr (Equiv.refl (Fin L)) (crossoverSourceHermitianComponentEquiv (k+1)).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin L × K[k+1] ↦ ℝ) e
  let μ := Measure.pi (fun _ : Fin L × P[k+1] ↦ gaussianReal 0 1)
  have hE : μ.map E = Measure.pi (fun _ : Fin L × K[k+1] ↦ gaussianReal 0 1) :=
    Measure.pi_map_piCongrLeft e (fun _ ↦ gaussianReal 0 1)
  have hG : Measurable G := by
    apply measurable_pi_iff.mpr
    intro i
    have hm (p : K[k+1]) : Measurable (fun x : Fin L × K[k+1] → ℝ ↦
        crossoverFilteredCoordinate (finRotate L).symm (Finset.range L) (crossoverScalarARWeight q L) x i p) := by
      unfold crossoverFilteredCoordinate crossoverFilteredInnovation
      fun_prop
    unfold G crossoverFilteredFrameField ginibreHermitianTangentOfComponents
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun j ↦ hm (.inl j)
    · exact measurable_pi_iff.mpr fun p ↦ Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (((hm (.inr (.inl p))).div_const _).prodMk ((hm (.inr (.inr p))).div_const _))
  rw [← hE, Measure.map_map hG E.measurable, Measure.map_map hH (hG.comp E.measurable)]
  congr 1
  funext x i
  change hermitianMatrixOfCoordinates (G (E x) i) = _
  unfold G crossoverFilteredFrameField crossoverSourceFilteredHermitian
  rw [← hermitianMatrixOfCoordinates_tangent_eq_crossoverCompactFrobeniusCoordinates]
  congr 2
  funext p
  unfold crossoverFilteredCoordinate crossoverFilteredInnovation
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let i' := ((finRotate L).symm ^ j) i
  let p' := (i', crossoverSourceHermitianComponentEquiv (k+1) p)
  have he : e p' = (i', p) := by simp [e, p']
  change E x (i', p) = x p'
  rw [← he]
  exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ) x p'

end NHBandPoisson
