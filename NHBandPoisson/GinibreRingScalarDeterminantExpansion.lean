module

public import NHBandPoisson.GinibreRingDeterminantAngularTrace
public import NHBandPoisson.GinibreRingRelativeUnitaryLinear
public import NHBandPoisson.GinibreRingAugmentedInverse

/-! The actual gauged scalar determinant has a uniform extensive
logarithm expansion in the retained near-flat chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)

set_option maxHeartbeats 9000000 in
theorem exists_crossoverLocalScalarDeterminant_log_error_and_norm (hk : 0<k) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε C K : ℝ, 0<ε ∧ 0<C ∧ 0<K ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R V V₁ : Fin (l+1) → M) (r : Fin (l+1) → ℝ),
      let Δ : ℂ := ((1-‖a‖^2:ℝ):ℂ)
      let R₁ (i : Fin (l+1)) := R i-Δ • (1:M)
      (∀ i, 0≤r i ∧ r i≤ε) →
      (∀ i, ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧
        ‖g (finRotate (l+1) i)-1‖≤r i ∧ ‖h (finRotate (l+1) i)-1‖≤r i ∧
        ‖R₁ i‖≤r i ∧ GinibreAffineMatrixControl (r i) ((k:ℝ)*(Real.exp 1+1)) (V i) 1 (V₁ i)) →
      let B (i : Fin (l+1)) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
      ∀ E : ℝ, 0≤E →
      (‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
        ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
        ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E) →
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let q := (k:ℂ)*G⁻¹ (.inl 0) (.inl 0)
      let ω := ginibreFlatAngularTraceCoefficient l k a*(∑ i, (V₁ i).trace)
      ‖crossoverLocalGaugedAugmented g h R V a-ginibreRingGaugedAugmentedFlat l k a‖≤
        C*Real.sqrt (∑ i, (r i)^2) ∧
      (IsUnit (crossoverLocalGaugedAugmented g h R V a).det ∧
        ‖(crossoverLocalGaugedAugmented g h R V a)⁻¹‖≤K) ∧
      ∃ z : ℂ, (crossoverLocalGaugedAugmented g h R V a).det =
        (ginibreRingGaugedAugmentedFlat l k a).det * Complex.exp z ∧
        ‖z-q*(∑ i, (R₁ i).trace)-ω‖≤C*((∑ i, (r i)^2)+E) := by
  let : Nonempty F := ⟨⟨0,hk⟩⟩
  let K := 1+(2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let D := 1000001+(k:ℝ)*(Real.exp 1+1)
  let S₀ := 9*(4*D+4*D^2)
  let w : ℝ := Fintype.card (Bool × (F×F))
  let ε := min (1/16) (6*K*w*S₀)⁻¹
  let C := 3*w^2*(K*S₀+2*K^2*S₀^2)+8*K*(k:ℝ)+3*w*S₀
  have hK : 0<K := by unfold K; positivity
  have hD : 0<D := by unfold D; positivity
  have hS₀ : 0<S₀ := by unfold S₀; positivity
  have hw : 0<w := by unfold w; exact_mod_cast Fintype.card_pos
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hC : 0<C := by unfold C; positivity
  refine ⟨ε,C,2*K,hε,hC,by positivity,?_⟩
  intro l hl a ha g h R V V₁ r Δ R₁ hr hSize B E hE hFrame G q ω
  let A (i : Fin (l+1)) := ginibreSpecialActualBlocks (g i) (h i)
  let T := ginibreRingScalarDeterminantTerms a R R₁ V V₁ A B
  let X₀ := G ⊗ₖ (1:P)
  let X₁ := ∑ j, (T j).linear
  let T₀ := ginibreRingScalarDeterminantTerms a R R₁ V (fun _ ↦ 0) A B
  let Y₁ := ∑ j, (T₀ j).linear
  let S := ∑ j, ‖(T j).scalar‖*(2*D*‖(T j).flatRight‖+2*‖(T j).flatLeft‖*D+4*D*D)
  have hε₁ : ε≤1/16 := min_le_left _ _
  have hε₂ : ε≤1 := hε₁.trans (by norm_num)
  have ha₁ : ‖a‖≤1 := by nlinarith only [ha,hδ,norm_nonneg a,sq_nonneg (‖a‖-1)]
  have hΔ : ‖Δ‖≤1 := by
    unfold Δ
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hδ.le.trans ha)]
    linarith only [sq_nonneg ‖a‖]
  obtain ⟨hG,hInv⟩ := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha
  have hInv' : ‖G⁻¹‖≤K := hInv.trans (by unfold K; linarith)
  have hD₀ : (0:ℝ)≤D := hD.le
  have hDextra : 0≤(k:ℝ)*(Real.exp 1+1) := by positivity
  have hD₁ : (1:ℝ)≤D := by unfold D; linarith only [hDextra]
  have hD₂ : (1000000:ℝ)≤D := by unfold D; linarith only [hDextra]
  have hV₁ (i : Fin (l+1)) : GinibreAffineMatrixControl (r i) D (V i) 1 (V₁ i) :=
    (hSize i).2.2.2.2.2.weaken (hr i).1 (by unfold D; linarith)
  have hΔ' : ‖(1:ℂ)-(‖a‖:ℂ)^2‖≤1 := by
    simpa only [Δ,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one] using hΔ
  have hScalar (j : Fin 9) : ‖(T j).scalar‖≤1 ∧ ‖(T j).flatLeft‖≤1 ∧ ‖(T j).flatRight‖≤1 := by
    fin_cases j <;>
      simp [T,ginibreRingScalarDeterminantTerms,ginibreSpecialFlatBlocks,Matrix.l2_opNorm_conjTranspose,
        norm_smul,norm_div,ha₁,hΔ] <;> norm_num <;> exact hΔ'
  have hControl (i : Fin (l+1)) (j : Fin 9) :
      GinibreAffineMatrixControl (r i) D ((T j).left i) (T j).flatLeft ((T j).linearLeft i) ∧
        GinibreAffineMatrixControl (r i) D ((T j).right i) (T j).flatRight ((T j).linearRight i) := by
    let n := finRotate (l+1) i
    have hri : 0≤r i := (hr i).1
    have hr16 : r i≤1/16 := (hr i).2.trans hε₁
    obtain ⟨hLeft,hRight,h11,h12,h21,h22⟩ := ginibreLocalSpecialCoefficients_affine_blocks
      (g i) (h i) hri hr16 (hSize i).1 (hSize i).2.1
    obtain ⟨hLeftN,hRightN,h11N,h12N,h21N,h22N⟩ := ginibreLocalSpecialCoefficients_affine_blocks
      (g n) (h n) hri hr16 (hSize i).2.2.1 (hSize i).2.2.2.1
    have hOne := (GinibreAffineMatrixControl.const (1:M) (r i)).weaken hri hD₀
    have hRad : GinibreAffineMatrixControl (r i) D (R i) (Δ • (1:M)) (R₁ i) := by
      have he : Δ • (1:M)+R₁ i=R i := by unfold R₁; abel
      rw [← he]
      exact (GinibreAffineMatrixControl.perturbation _ _ (hSize i).2.2.2.2.1).weaken hri hD₁
    fin_cases j <;>
      simp only [T,ginibreRingScalarDeterminantTerms,ginibreSpecialFlatBlocks,Matrix.cons_val_succ,
        Matrix.cons_val_zero,ginibreSpecialActualBlocks] <;>
      apply And.intro <;>
      first
      | exact hOne
      | exact hRad
      | exact hV₁ i
      | exact hLeft.weaken hri hD₂
      | exact hRight.weaken hri hD₂
      | exact h11N.weaken hri hD₂
      | exact h12N.weaken hri hD₂
      | exact h21.weaken hri hD₂
      | exact h22.weaken hri hD₂
      | exact hLeftN.conjTranspose.weaken hri hD₂
      | exact hRight.conjTranspose.weaken hri hD₂
  have hS : 0≤S := by unfold S; positivity
  have hSle : S≤S₀ := by
    unfold S S₀
    calc
      _ ≤ ∑ _ : Fin 9, (4*D+4*D^2) := by
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨h₁,h₂,h₃⟩ := hScalar j
        calc
          _ ≤ 1*(2*D*1+2*1*D+4*D*D) := by gcongr
          _ = _ := by ring
      _ = _ := by norm_num [nsmul_eq_mul]; ring
  have hSmall : K*(3*w*(S*ε))≤1/2 := by
    have hd : ε≤(6*K*w*S₀)⁻¹ := min_le_right _ _
    calc
      _ ≤ K*(3*w*(S₀*(6*K*w*S₀)⁻¹)) := by gcongr
      _ = _ := by field_simp; ring
  have hFlat := sum_flat_ginibreRingScalarDeterminantTerms hl a R R₁ V V₁ A B
  obtain ⟨hNorm,hInverse,z,hDet,hZ⟩ := exists_ginibreShiftedTensorDeterminantExpansion_and_inverse T a hG
    (ginibreRingScalarDeterminantTerms_offset a R R₁ V V₁ A B) r (fun i ↦ (hr i).1) hε.le hε₂
    (fun i ↦ (hr i).2) (fun _ ↦ D) (fun _ ↦ D) (fun j i ↦ (hControl i j).1)
    (fun j i ↦ (hControl i j).2) hInv' hFlat hSmall
  have hActual := sum_actual_crossoverLocalScalarDeterminantTerms hl a g h R R₁ V V₁ B
  rw [hActual,Matrix.det_submatrix_equiv_self] at hDet
  rw [hActual,Matrix.det_submatrix_equiv_self,Matrix.inv_submatrix_equiv,
    ginibreL2OperatorNorm_submatrix_equiv] at hInverse
  have hFlatMatrix : (ginibreRingGaugedAugmentedFlat l k a).submatrix
      (ginibreRingAugmentedTensorEquiv l k) (ginibreRingAugmentedTensorEquiv l k)=X₀ :=
    ginibreRingGaugedAugmented_flat a (1:U)
  have hActualNorm : ‖crossoverLocalGaugedAugmented g h R V a-ginibreRingGaugedAugmentedFlat l k a‖≤
      C*Real.sqrt (∑ i, (r i)^2) := by
    let e := ginibreRingAugmentedTensorEquiv l k
    rw [← ginibreL2OperatorNorm_submatrix_equiv _ e]
    change ‖(crossoverLocalGaugedAugmented g h R V a).submatrix e e-
      (ginibreRingGaugedAugmentedFlat l k a).submatrix e e‖≤_
    rw [hFlatMatrix,← hActual]
    apply hNorm.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left hSle (by positivity : 0≤3*w)).trans ?_
    unfold C
    linarith only [show 0≤3*w^2*(K*S₀+2*K^2*S₀^2) by positivity,show 0≤8*K*(k:ℝ) by positivity]

  have hDetFlat : X₀.det=(ginibreRingGaugedAugmentedFlat l k a).det := by
    rw [← Matrix.det_submatrix_equiv_self (ginibreRingAugmentedTensorEquiv l k)]
    exact congrArg Matrix.det (ginibreRingGaugedAugmented_flat a (1:U)).symm
  obtain ⟨hL,hR,h11,h12,h21,h22⟩ := hFrame
  have hTrace := norm_ginibreRingScalarDeterminantLinearTrace_sub_radial_le a ha₁ hG hInv' hE
    R R₁ V (fun _ ↦ 0) A B hL hR h11 h12 h21 h22
  simp only [Matrix.trace_zero,Finset.sum_const_zero,norm_zero,add_zero] at hTrace
  have hPhase := ginibreRingScalarDeterminantLinearTrace_sub_zeroAngle a hG R R₁ V V₁ A B
  change (X₀⁻¹*X₁).trace-(X₀⁻¹*Y₁).trace=ω at hPhase
  have hDiff : (X₀⁻¹*X₁).trace=(X₀⁻¹*Y₁).trace+ω := by
    calc
      _ = ((X₀⁻¹*X₁).trace-(X₀⁻¹*Y₁).trace)+(X₀⁻¹*Y₁).trace := by abel
      _ = _ := by rw [hPhase]; abel
  refine ⟨hActualNorm,hInverse,z,hDet.trans (congrArg (fun d ↦ d*Complex.exp z) hDetFlat),?_⟩
  let b := q*(∑ i, (R₁ i).trace)
  have he : z-b-ω=(z-(X₀⁻¹*X₁).trace)+((X₀⁻¹*Y₁).trace-b) := by rw [hDiff]; abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add hZ hTrace).trans
  have hD' : 0≤3*w^2*(K*S₀+2*K^2*S₀^2) := by positivity
  have hRad : 0≤∑ i, (r i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    _ ≤ 3*w^2*(K*S₀+2*K^2*S₀^2)*(∑ i, (r i)^2)+8*K*(k:ℝ)*E := by
      gcongr
    _ ≤ _ := by
      unfold C
      have h := mul_nonneg hD' hE
      have h' := mul_nonneg (show 0≤8*K*(k:ℝ) by positivity) hRad
      have hExtra := mul_nonneg (show 0≤3*w*S₀ by positivity) (add_nonneg hRad hE)
      nlinarith only [h,h',hExtra]

theorem exists_ginibreRingScalarDeterminant_log_error_and_norm (hk : 0<k) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R Ξ : Fin (l+1) → M) (u : Fin (l+1) → U) (r : Fin (l+1) → ℝ),
      ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, u (finRotate (l+1) i)=u i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      let Δ : ℂ := ((1-‖a‖^2:ℝ):ℂ)
      let R₁ (i : Fin (l+1)) := R i-Δ • (1:M)
      (∀ i, 0≤r i ∧ r i≤ε) →
      (∀ i, ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧
        ‖g (finRotate (l+1) i)-1‖≤r i ∧ ‖h (finRotate (l+1) i)-1‖≤r i ∧
        ‖R₁ i‖≤r i ∧ ginibreMatrixOperatorNorm (Ξ i)≤r i) →
      let B (i : Fin (l+1)) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
      ∀ E : ℝ, 0≤E →
      (‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
        ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
        ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E) →
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let q := (k:ℂ)*G⁻¹ (.inl 0) (.inl 0)
      let ω := ginibreFlatAngularTraceCoefficient l k a*((-Complex.I)*(∑ i, (Ξ i).trace))
      ‖ginibreRingGaugedAugmented g h R u a-ginibreRingGaugedAugmentedFlat l k a‖≤
        C*Real.sqrt (∑ i, (r i)^2) ∧
      ∃ z : ℂ, (ginibreRingGaugedAugmented g h R u a).det =
        (ginibreRingGaugedAugmentedFlat l k a).det * Complex.exp z ∧
        ‖z-q*(∑ i, (R₁ i).trace)-ω‖≤C*((∑ i, (r i)^2)+E) := by
  obtain ⟨ε,C,K,hε,hC,_,H⟩ := exists_crossoverLocalScalarDeterminant_log_error_and_norm hk hδ
  let η := min ε 1
  refine ⟨η,C,lt_min hε zero_lt_one,hC,?_⟩
  intro l hl a ha g h R Ξ u r hΞ hu Δ R₁ hr hSize B E hE hFrame G q ω
  let V (i : Fin (l+1)) := ginibreRingRelativeUnitary u i (finRotate (l+1) i)
  let V₁ (i : Fin (l+1)) := -((u i).val*(Complex.I • Ξ i)*(u i).valᴴ)
  have hR (i : Fin (l+1)) : 0≤r i ∧ r i≤ε :=
    ⟨(hr i).1,(hr i).2.trans (min_le_left _ _)⟩
  have hPhase (i : Fin (l+1)) :
      GinibreAffineMatrixControl (r i) ((k:ℝ)*(Real.exp 1+1)) (V i) 1 (V₁ i) ∧
      (V₁ i).trace=(-Complex.I)*(Ξ i).trace := by
    obtain ⟨_,hV,hTrace⟩ := ginibreRingRelativeUnitary_adjacent_affine hk u Ξ hΞ hu i
      (hr i).1 ((hr i).2.trans (min_le_right _ _)) (hSize i).2.2.2.2.2
    refine ⟨hV,?_⟩
    unfold V₁
    rw [Matrix.trace_neg,hTrace,neg_mul]
  have hFields (i : Fin (l+1)) :
      ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧
        ‖g (finRotate (l+1) i)-1‖≤r i ∧ ‖h (finRotate (l+1) i)-1‖≤r i ∧
        ‖R₁ i‖≤r i ∧ GinibreAffineMatrixControl (r i) ((k:ℝ)*(Real.exp 1+1)) (V i) 1 (V₁ i) := by
    obtain ⟨hg,hh,hg',hh',hRad,_⟩ := hSize i
    exact ⟨hg,hh,hg',hh',hRad,(hPhase i).1⟩
  have ho := H l hl a ha g h R V V₁ r hR hFields E hE hFrame
  have hV : (∑ i, (V₁ i).trace)=(-Complex.I)*(∑ i, (Ξ i).trace) := by
    simp only [fun i ↦ (hPhase i).2,Finset.mul_sum]
  dsimp only at ho
  rw [crossoverLocalGaugedAugmented_eq, hV] at ho
  exact ⟨ho.1,ho.2.2⟩

theorem exists_ginibreRingScalarDeterminant_log_error (hk : 0<k) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (g h R Ξ : Fin (l+1) → M) (u : Fin (l+1) → U) (r : Fin (l+1) → ℝ),
      ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, u (finRotate (l+1) i)=u i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      let Δ : ℂ := ((1-‖a‖^2:ℝ):ℂ)
      let R₁ (i : Fin (l+1)) := R i-Δ • (1:M)
      (∀ i, 0≤r i ∧ r i≤ε) →
      (∀ i, ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧
        ‖g (finRotate (l+1) i)-1‖≤r i ∧ ‖h (finRotate (l+1) i)-1‖≤r i ∧
        ‖R₁ i‖≤r i ∧ ginibreMatrixOperatorNorm (Ξ i)≤r i) →
      let B (i : Fin (l+1)) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
      ∀ E : ℝ, 0≤E →
      (‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
        ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
        ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E) →
      let G := ginibreFlatAugmentedSiteEdge (l+1) a
      let q := (k:ℂ)*G⁻¹ (.inl 0) (.inl 0)
      let ω := ginibreFlatAngularTraceCoefficient l k a*((-Complex.I)*(∑ i, (Ξ i).trace))
      ∃ z : ℂ, (ginibreRingGaugedAugmented g h R u a).det =
        (ginibreRingGaugedAugmentedFlat l k a).det * Complex.exp z ∧
        ‖z-q*(∑ i, (R₁ i).trace)-ω‖≤C*((∑ i, (r i)^2)+E) := by
  obtain ⟨ε,C,hε,hC,H⟩ := exists_ginibreRingScalarDeterminant_log_error_and_norm hk hδ
  refine ⟨ε,C,hε,hC,?_⟩
  intro l hl a ha g h R Ξ u r hΞ hu Δ R₁ hr hSize B E hE hFrame G q ω
  exact (H l hl a ha g h R Ξ u r hΞ hu hr hSize E hE hFrame).2

end NHBandPoisson
