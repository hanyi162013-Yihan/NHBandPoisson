module

public import NHBandPoisson.RectangleCountRegion
public import NHBandPoisson.RotatedRectangleCountLimit
public import NHBandPoisson.PartitionDiskRate

/-! The finite comparison across all cuts for rectangles of arbitrary
orientation, with the same collar size as for disks. -/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal NNReal

namespace NHBandPoisson

theorem OpenPathPartition.eigenvalueCount_smul_of_ne_zero {W ℓ : ℕ}
    (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ) (S : Set ℂ)
    {u : ℂ} (hu : u≠0) :
    (P.eigenvalueCount S (u • A):ℝ)=
      P.eigenvalueCount ((fun z : ℂ ↦ z*u) ⁻¹' S) A := by
  induction P with
  | single _ =>
    exact eigenvalueCountIn_smul_of_ne_zero A S hu
  | @split L M P ih =>
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    change ((eigenvalueCountIn (u • A.submatrix eL eL) S+P.eigenvalueCount S (u • A.submatrix eR eR):ℕ):ℝ)=_
    simp only [OpenPathPartition.eigenvalueCount,Nat.cast_add]
    rw [eigenvalueCountIn_smul_of_ne_zero _ S hu,ih]

private theorem lintegral_ringPartitionCountGap_preimage_mul_unit {W ℓ : ℕ}
    (P : OpenPathPartition ℓ) {S : Set ℂ} (hS : MeasurableSet S) (u : ℂ) (hu : ‖u‖₊=1) :
    let T := (fun z : ℂ ↦ z*u) ⁻¹' S
    (∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal
      |(eigenvalueCountIn A T:ℝ)-(P.eigenvalueCount T (cutPeriodicWrap A):ℝ)| ∂matrixLaw W ℓ)=
    (∫⁻ A : BandMatrix W ℓ, ENNReal.ofReal
      |(eigenvalueCountIn A S:ℝ)-(P.eigenvalueCount S (cutPeriodicWrap A):ℝ)| ∂matrixLaw W ℓ) := by
  have hu₀ : u≠0 := fun h ↦ by simp [h] at hu
  let F (A : BandMatrix W ℓ) := u • A
  have hF : Measurable F :=
    ((continuous_const : Continuous (fun _ : BandMatrix W ℓ ↦ u)).smul continuous_id).measurable
  have hMap : MeasurePreserving F (matrixLaw W ℓ) (matrixLaw W ℓ) :=
    ⟨hF,matrixLaw_map_smul_unit W ℓ u hu⟩
  let g (A : BandMatrix W ℓ) := ENNReal.ofReal
    |(eigenvalueCountIn A S:ℝ)-(P.eigenvalueCount S (cutPeriodicWrap A):ℝ)|
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((measurable_eigenvalueCountIn_real hS).sub
        ((P.measurable_eigenvalueCount_real S hS).comp (continuous_cutPeriodicWrap W ℓ).measurable)))
  have hEq (A : BandMatrix W ℓ) : g (F A)=
      ENNReal.ofReal |(eigenvalueCountIn A ((fun z : ℂ ↦ z*u) ⁻¹' S):ℝ)-
        (P.eigenvalueCount ((fun z : ℂ ↦ z*u) ⁻¹' S) (cutPeriodicWrap A):ℝ)| := by
    unfold g F
    rw [cutPeriodicWrap_smul,eigenvalueCountIn_smul_of_ne_zero A S hu₀,
      P.eigenvalueCount_smul_of_ne_zero _ S hu₀]
  simpa only [hEq] using hMap.lintegral_comp hg

private theorem expectedOpenCount_preimage_mul_unit (W ℓ : ℕ) {S : Set ℂ}
    (hS : MeasurableSet S) (u : ℂ) (hu : ‖u‖₊=1) :
    expectedOpenCount W ℓ ((fun z : ℂ ↦ z*u) ⁻¹' S)=expectedOpenCount W ℓ S := by
  have hu₀ : u≠0 := fun h ↦ by simp [h] at hu
  let F (A : BandMatrix W ℓ) := u • A
  have hF : Measurable F :=
    ((continuous_const : Continuous (fun _ : BandMatrix W ℓ ↦ u)).smul continuous_id).measurable
  have hMap : MeasurePreserving F (openMatrixLaw W ℓ) (openMatrixLaw W ℓ) :=
    ⟨hF,openMatrixLaw_map_smul_unit W ℓ u hu⟩
  let g (A : BandMatrix W ℓ) := ENNReal.ofReal (eigenvalueCountIn A S:ℝ)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_eigenvalueCountIn_real hS)
  have hEq (A : BandMatrix W ℓ) :
      g (F A)=ENNReal.ofReal (eigenvalueCountIn A ((fun z : ℂ ↦ z*u) ⁻¹' S):ℝ) := by
    unfold g F
    rw [eigenvalueCountIn_smul_of_ne_zero A S hu₀]
  simpa only [expectedOpenCount,hEq,g] using hMap.lintegral_comp hg

/-- Rectangle case of Lemma 4.4. Multiply the block collar size by
(W) to obtain the collar size in scalar sites. -/
theorem exists_ringPartition_rectangleCount_comparison
    {δ D R₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀) :
    ∃ A>0, ∃ B>0, ∀ {W m h : ℕ} (P : OpenPathPartition (m+3)),
      P.minimumLength (2*h) → 0<W → 0<h → 2*h+2*h<m+3 →
      A*(W:ℝ)*Real.log (((m+3)*W:ℕ):ℝ)≤(↑(h-1):ℝ) →
      ∀ (a b c d : ℝ), a<b → c<d → ((b-a)+(d-c))/Real.pi≤R₀ →
      ∀ u : ℂ, ‖u‖₊=1 →
      let S := (fun z : ℂ ↦ z*u) ⁻¹' planarRectangle a b c d
      S⊆bulk δ →
      (∫⁻ X : BandMatrix W (m+3), ENNReal.ofReal
        |(eigenvalueCountIn X S:ℝ)-(P.eigenvalueCount S (cutPeriodicWrap X):ℝ)| ∂matrixLaw W (m+3))≤
        ((P.cutCount+1:ℕ):ℝ≥0∞)*cutCollarExpectedCount W h S+
        ENNReal.ofReal (B*(((m+3)*W:ℕ):ℝ)^(-D)) := by
  obtain ⟨A,hA,B,hB,hCompare⟩ := exists_ringPartition_count_comparison hδ hδ' hD hR₀
  refine ⟨A,hA,B,hB,?_⟩
  intro W m h P hP hW hh hr hScale a b c d hab hcd hSize u hu
  dsimp only
  intro hBulk
  let Q := planarRectangle a b c d
  have hu₀ : u≠0 := fun h ↦ by simp [h] at hu
  have hu₁ : ‖u‖=1 := congrArg ((↑) : ℝ≥0 → ℝ) hu
  have hQ : Q⊆bulk δ := by
    intro z hz
    have hMem : z*u⁻¹∈(fun w : ℂ ↦ w*u) ⁻¹' Q := by
      change (z*u⁻¹)*u∈Q
      rwa [mul_assoc,inv_mul_cancel₀ hu₀,mul_one]
    have h := hBulk hMem
    change ‖z*u⁻¹‖^2≤1-δ at h
    rwa [norm_mul,norm_inv,hu₁,inv_one,mul_one] at h
  have hClosed : IsClosed (bulk δ) := isClosed_le (continuous_norm.pow 2) continuous_const
  have hBoundary : planarRectangleBoundary a b c d⊆bulk δ := by
    intro z hz
    exact closure_minimal hQ hClosed (by rw [closure_planarRectangle hab hcd]; exact hz.1)
  rw [lintegral_ringPartitionCountGap_preimage_mul_unit P (measurableSet_planarRectangle a b c d) u hu]
  simp only [cutCollarExpectedCount,expectedOpenCount_preimage_mul_unit _ _
    (measurableSet_planarRectangle a b c d) u hu]
  exact hCompare P hP hW hh hr hScale (SpectralCountRegion.rectangle a b c d hab.le hcd.le) hSize hBoundary

end NHBandPoisson
