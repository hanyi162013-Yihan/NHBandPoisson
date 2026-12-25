module

public import NHBandPoisson.CrossoverCenterPhysicalTensorTerms
public import NHBandPoisson.GinibreRingScalarDeterminantExpansion
public import NHBandPoisson.GinibreShiftedTensorQuadraticDeterminant
public import NHBandPoisson.GinibreMatrixExponentialQuadraticControl
public import NHBandPoisson.CrossoverRankOneWindingPhase
public import NHBandPoisson.CrossoverBulkScalarRadialJet

/-! The nine local site-edge contributions give the quadratic
trace-log expansion of the scalar extensive determinant at bulk energy. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M

def crossoverBulkPhysicalSpecialLinear (x y : X) : Block :=
  let b := crossoverCenterPhysicalPositiveLocalLinear x y
  let t := crossoverPhysicalPositiveThetaLinear x y
  ⟨t.1,t.2,b.toBlocks₁₁,b.toBlocks₁₂,b.toBlocks₂₁,b.toBlocks₂₂⟩

def crossoverBulkPhysicalSpecialQuadratic (x y : X) : Block :=
  let b := crossoverCenterPhysicalPositiveLocalQuadratic x y
  let t := crossoverPhysicalPositiveThetaQuadratic x y
  ⟨t.1,t.2,b.toBlocks₁₁,b.toBlocks₁₂,b.toBlocks₂₁,b.toBlocks₂₂⟩

theorem crossoverBulkPhysicalSpecialLinear_eq (x y : X) :
    crossoverBulkPhysicalSpecialLinear x y =
      ginibreSpecialLinearFrameBlocks (-ginibreFrameLinearPart x) (ginibreFrameLinearPart y) := by
  unfold crossoverBulkPhysicalSpecialLinear crossoverCenterPhysicalPositiveLocalLinear crossoverCenterPositiveCovarianceLinear
    crossoverPhysicalPositiveThetaLinear crossoverPositiveThetaLinear ginibreSpecialLinearFrameBlocks ginibreSpecialLinearFormula
  dsimp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂]
  congr 1 <;> simp only [sub_eq_add_neg,← neg_smul] <;> congr 1 <;> norm_num [smul_eq_mul]
  all_goals abel

def crossoverBulkPhysicalTensorLeftQuadratic (x : J[l]→X) : Fin 9→J[l]→M :=
  let Q i := crossoverBulkPhysicalSpecialQuadratic (x ((finRotate (l+1)).symm i)) (x i)
  let next := finRotate (l+1)
  ![fun _ ↦ 0, fun i ↦ (Q i).leftMean,fun i ↦ (Q i).rightMean,
    fun i ↦ (Q (next i)).leftMeanᴴ,fun i ↦ (Q i).rightMeanᴴ,fun i ↦ (Q (next i)).topLeft,
    fun i ↦ (Q i).bottomRight,fun i ↦ (Q (next i)).topRight,fun i ↦ (Q i).bottomLeft]

def crossoverBulkPhysicalTensorRightQuadratic (Y R₂ : J[l]→M) : Fin 9→J[l]→M :=
  let Q i := (1/2:ℂ) • ((-Complex.I) • Y i)^2
  ![R₂,fun _ ↦ 0,fun _ ↦ 0,Q,fun _ ↦ 0,Q,fun _ ↦ 0,Q,fun _ ↦ 0]

set_option maxHeartbeats 12000000 in
theorem exists_crossoverBulkPhysicalDeterminant_quadratic_error_withEnergyBound
    {δ K₀ : ℝ} (hδ : 0<δ) (hK₀ : 0≤K₀) :
    ∃ C H ε : ℝ, 0≤C ∧ 0≤H ∧ 0<ε ∧ ∀ l : ℕ,3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (x : J[l]→HermitianMatrixCoordinates (k+1)) (Y R R₁ R₂ : J[l]→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
        (r : J[l]→ℝ) {ρ : ℝ},0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) →
      (∀ i,‖Y i‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      (∀ i,GinibreQuadraticMatrixControl (r i) K₀ (R i) (((1-‖a‖^2:ℝ):ℂ) • 1) (R₁ i) (R₂ i)) →
      let g := crossoverCenterPhysicalBackward x
      let h := crossoverCenterPhysicalForward x
      let V := crossoverCenterPhysicalAngular Y
      let A (i : J[l]) := ginibreSpecialActualBlocks (g i) (h i)
      let B (i : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
      let T := ginibreRingScalarDeterminantTerms a R R₁ V (fun i ↦ (-Complex.I) • Y i) A B
      let X₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix (Fin (k+1)×Fin (k+1)) (Fin (k+1)×Fin (k+1)) ℂ)
      let X₁ := ∑ j, (T j).linear
      let X₂ := ∑ j, (T j).quadratic (crossoverBulkPhysicalTensorLeftQuadratic x j)
        (crossoverBulkPhysicalTensorRightQuadratic Y R₂ j)
      let Xf := crossoverLocalGaugedAugmented g h R V a
      ∃ z : ℂ,Xf.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*Complex.exp z ∧
        ‖z-((X₀⁻¹*X₁).trace+crossoverEdgeTraceLogCoefficient X₀ X₁ X₂)‖≤C*ρ*∑ i,(r i)^2 ∧
        z.re-((X₀⁻¹*X₁).trace).re≤H*∑ i,(r i)^2 := by
  obtain ⟨K₁,d,hK₁,hd,hFrame⟩ := exists_crossoverPhysicalPositiveCoefficients_control k
  let K := K₀+K₁+4
  let L := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let q := (Fintype.card (Bool×(Fin (k+1)×Fin (k+1))):ℝ)
  let b := 270*K^2
  let C := 18*q^3*(L*b)^3+3*q^2*(L*b)+4*q^2*(L*b)^2
  let H := 3*q^2*(L*b+2*(L*b)^2)
  let ε := min d (min 1 (2*L*(3*q*b))⁻¹)
  have hK : 0<K := by unfold K; positivity
  have hL : 0<L := by unfold L; positivity
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0<b := by unfold b; positivity
  refine ⟨C,H,ε,by unfold C; positivity,by unfold H; positivity,lt_min hd (lt_min zero_lt_one (by positivity)),?_⟩
  intro l hLen a ha x Y R R₁ R₂ r ρ hρ hρε hr hY hxPrev hx hxNext hR g h V A B T X₀ X₁ X₂ Xf
  let next := finRotate (l+1)
  let prev := next.symm
  have hρ₁ : ρ≤1 := hρε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρδ : ρ≤d := hρε.trans (min_le_left _ _)
  have hK' : K₁≤K := by unfold K; linarith
  have hK4 : 4≤K := by unfold K; linarith
  have hKR : K₀≤K := by unfold K; linarith
  have hId (i : J[l]) : GinibreQuadraticMatrixControl (r i) K (1:M) 1 0 0 := by
    have h := (GinibreQuadraticMatrixControl.const (r i) (hr i).1 (1:M)).weaken (hr i).1
      (D:=K) (by rw [norm_one]; linarith)
    exact h
  have hAngle (i : J[l]) : GinibreQuadraticMatrixControl (r i) K (V i) 1
      ((-Complex.I) • Y i) ((1/2:ℂ) • ((-Complex.I) • Y i)^2) := by
    have hZ : ‖(-Complex.I) • Y i‖≤r i := by simpa only [norm_smul,norm_neg,Complex.norm_I,one_mul] using hY i
    exact (ginibreMatrixExponential_quadratic_control (Nat.succ_pos k) _ (hr i).1
      ((hr i).2.trans hρ₁) hZ).weaken (hr i).1 hK4
  have hLft (j : Fin 9) (i : J[l]) : GinibreQuadraticMatrixControl (r i) K ((T j).left i) (T j).flatLeft
      ((T j).linearLeft i) (crossoverBulkPhysicalTensorLeftQuadratic x j i) := by
    obtain ⟨h11,h12,h21,h22,hΘ₁,hΘ₂⟩ := hFrame (x (prev i)) (x i) (hr i).1
      ((hr i).2.trans hρδ) (hxPrev i) (hx i)
    obtain ⟨h11',h12',h21',h22',hΘ₁',hΘ₂'⟩ := hFrame (x i) (x (next i)) (hr i).1
      ((hr i).2.trans hρδ) (hx i) (hxNext i)
    fin_cases j
    · exact hId i
    · exact hΘ₁.weaken (hr i).1 hK'
    · exact hΘ₂.weaken (hr i).1 hK'
    · change GinibreQuadraticMatrixControl (r i) K
        (ginibreLocalSpecialThetaLeft (g (next i)) (h (next i)))ᴴ (((1/3:ℂ) • (1:M))ᴴ)
        (crossoverPhysicalPositiveThetaLinear (x (prev (next i))) (x (next i))).1ᴴ
        (crossoverPhysicalPositiveThetaQuadratic (x (prev (next i))) (x (next i))).1ᴴ
      simp only [g,crossoverCenterPhysicalBackward,prev,next,Equiv.symm_apply_apply]
      exact hΘ₁'.conjTranspose.weaken (hr i).1 hK'
    · exact hΘ₂.conjTranspose.weaken (hr i).1 hK'
    · change GinibreQuadraticMatrixControl (r i) K
        (ginibreLocalSpecialEdgeCovariance (g (next i)) (h (next i))).toBlocks₁₁ ((2/9:ℂ) • (1:M))
        (crossoverCenterPhysicalPositiveLocalLinear (x (prev (next i))) (x (next i))).toBlocks₁₁
        (crossoverCenterPhysicalPositiveLocalQuadratic (x (prev (next i))) (x (next i))).toBlocks₁₁
      simp only [g,crossoverCenterPhysicalBackward,prev,next,Equiv.symm_apply_apply]
      exact h11'.weaken (hr i).1 hK'
    · exact h22.weaken (hr i).1 hK'
    · change GinibreQuadraticMatrixControl (r i) K
        (ginibreLocalSpecialEdgeCovariance (g (next i)) (h (next i))).toBlocks₁₂ ((1/9:ℂ) • (1:M))
        (crossoverCenterPhysicalPositiveLocalLinear (x (prev (next i))) (x (next i))).toBlocks₁₂
        (crossoverCenterPhysicalPositiveLocalQuadratic (x (prev (next i))) (x (next i))).toBlocks₁₂
      simp only [g,crossoverCenterPhysicalBackward,prev,next,Equiv.symm_apply_apply]
      exact h12'.weaken (hr i).1 hK'
    · exact h21.weaken (hr i).1 hK'
  have hRgt (j : Fin 9) (i : J[l]) : GinibreQuadraticMatrixControl (r i) K ((T j).right i) (T j).flatRight
      ((T j).linearRight i) (crossoverBulkPhysicalTensorRightQuadratic Y R₂ j i) := by
    fin_cases j
    · exact (hR i).weaken (hr i).1 hKR
    · exact hId i
    · exact hId i
    · exact hAngle i
    · exact hId i
    · exact hAngle i
    · exact hId i
    · exact hAngle i
    · exact hId i
  have ha₁ : ‖a‖≤1 := le_of_sq_le_sq (by nlinarith only [ha,hδ]) zero_le_one
  have hSc (j : Fin 9) : ‖(T j).scalar‖≤1 := by
    fin_cases j <;> simp [T,ginibreRingScalarDeterminantTerms,ha₁]
  let b' : ℝ := ∑ j : Fin 9,30*‖(T j).scalar‖*K*K
  have hb'₀ : 0≤b' := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hb' : b'≤b := by
    calc
      _ ≤ ∑ _j : Fin 9,(30:ℝ)*1*K*K := Finset.sum_le_sum fun j _ ↦ by gcongr; exact hSc j
      _ = b := by simp [b,nsmul_eq_mul]; ring
  have hSmall : L*(3*q*b'*ρ)≤1/2 := by
    calc
      _ ≤ L*(3*q*b*(2*L*(3*q*b))⁻¹) := by
        gcongr
        exact hρε.trans ((min_le_right _ _).trans (min_le_right _ _))
      _ = _ := by field_simp
  have hFlat := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha
  have hSum : (∑ j,(T j).flat)=X₀ := sum_flat_ginibreRingScalarDeterminantTerms hLen a R R₁ V _ A B
  obtain ⟨z,hDet,hErr,u,hu,hU⟩ := exists_ginibreShiftedTensorQuadraticDeterminant_withEnergyBound T
    (crossoverBulkPhysicalTensorLeftQuadratic x) (crossoverBulkPhysicalTensorRightQuadratic Y R₂) a hFlat.1
    (ginibreRingScalarDeterminantTerms_offset a R R₁ V _ A B) r hρ hρ₁ hr hL.le (fun _ ↦ K) (fun _ ↦ K)
    hLft hRgt hFlat.2 hSum hSmall
  have hX₀ : X₀.det≠0 := (ginibreKronecker_one_det_inv
    (ginibreFlatAugmentedSiteEdge (l+1) a) hFlat.1).1.ne_zero
  have hExp : Complex.exp z=Complex.exp u := mul_left_cancel₀ hX₀ (hDet.symm.trans hu)
  have hRe : z.re=u.re := Real.exp_injective (by
    simpa only [Complex.norm_exp] using congrArg norm hExp)
  have hSize : z.re-((X₀⁻¹*X₁).trace).re≤H*∑ i,(r i)^2 := by
    rw [hRe,← Complex.sub_re]
    exact (Complex.re_le_norm _).trans (hU.trans (by unfold H; gcongr))
  let e := ginibreRingAugmentedTensorEquiv l (k+1)
  have hReindex : (∑ j,(T j).actual)=Xf.submatrix e e :=
    sum_actual_crossoverLocalScalarDeterminantTerms hLen a g h R R₁ V _ B
  rw [hReindex,Matrix.det_submatrix_equiv_self] at hDet
  have hDetFlat : X₀.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det := by
    rw [← Matrix.det_submatrix_equiv_self (ginibreRingAugmentedTensorEquiv l (k+1))]
    exact congrArg Matrix.det (ginibreRingGaugedAugmented_flat a (1:ComplexUnitary F)).symm
  rw [hDetFlat] at hDet
  exact ⟨z,hDet,hErr.trans (by unfold C; gcongr),hSize⟩

set_option maxHeartbeats 12000000 in
theorem exists_crossoverBulkPhysicalDeterminant_quadratic_error
    {δ K₀ : ℝ} (hδ : 0<δ) (hK₀ : 0≤K₀) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧ ∀ l : ℕ,3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (x : J[l]→HermitianMatrixCoordinates (k+1)) (Y R R₁ R₂ : J[l]→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
        (r : J[l]→ℝ) {ρ : ℝ},0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) →
      (∀ i,‖Y i‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      (∀ i,GinibreQuadraticMatrixControl (r i) K₀ (R i) (((1-‖a‖^2:ℝ):ℂ) • 1) (R₁ i) (R₂ i)) →
      let g := crossoverCenterPhysicalBackward x
      let h := crossoverCenterPhysicalForward x
      let V := crossoverCenterPhysicalAngular Y
      let A (i : J[l]) := ginibreSpecialActualBlocks (g i) (h i)
      let B (i : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
      let T := ginibreRingScalarDeterminantTerms a R R₁ V (fun i ↦ (-Complex.I) • Y i) A B
      let X₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix (Fin (k+1)×Fin (k+1)) (Fin (k+1)×Fin (k+1)) ℂ)
      let X₁ := ∑ j, (T j).linear
      let X₂ := ∑ j, (T j).quadratic (crossoverBulkPhysicalTensorLeftQuadratic x j)
        (crossoverBulkPhysicalTensorRightQuadratic Y R₂ j)
      let Xf := crossoverLocalGaugedAugmented g h R V a
      ∃ z : ℂ,Xf.det=(ginibreRingGaugedAugmentedFlat l (k+1) a).det*Complex.exp z ∧
        ‖z-((X₀⁻¹*X₁).trace+crossoverEdgeTraceLogCoefficient X₀ X₁ X₂)‖≤C*ρ*∑ i,(r i)^2 := by
  obtain ⟨C,H,ε,hC,_,hε,hExpand⟩ := exists_crossoverBulkPhysicalDeterminant_quadratic_error_withEnergyBound
    (k:=k) hδ hK₀
  refine ⟨C,ε,hC,hε,?_⟩
  intro l hl a ha x Y R R₁ R₂ r ρ hρ hρε hr hY hxp hx hxn hR g h V A B T X₀ X₁ X₂ Xf
  obtain ⟨z,hz,hErr,_⟩ := hExpand l hl a ha x Y R R₁ R₂ r hρ hρε hr hY hxp hx hxn hR
  exact ⟨z,hz,hErr⟩

set_option maxHeartbeats 4800000 in
theorem trace_crossoverBulkPhysicalLinear_eq_radial_add_angle
    (a : ℂ) (ha : ‖a‖≤1) (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (x : J[l]→X) (hClosed : ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1)
    (Y R R₁ : J[l]→M) :
    let A (i : J[l]) := ginibreSpecialActualBlocks (crossoverCenterPhysicalBackward x i)
      (crossoverCenterPhysicalForward x i)
    let B (i : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
    let V := crossoverCenterPhysicalAngular Y
    let T := ginibreRingScalarDeterminantTerms a R R₁ V (fun i ↦ (-Complex.I) • Y i) A B
    let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
    let G := G₀ ⊗ₖ (1:P)
    (G⁻¹*(∑ j, (T j).linear)).trace =
      ((k+1:ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(R₁ i).trace) +
        (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(Y i).trace) := by
  intro A B V T G₀ G
  let prev := (finRotate (l+1)).symm
  let g (i : J[l]) := -ginibreFrameLinearPart (x (prev i))
  let h (i : J[l]) := ginibreFrameLinearPart (x i)
  have hRight : (∑ i,(h i).trace)=0 := sum_trace_ginibreFrameLinearPart_eq_zero_of_closed x hClosed
  have hLeft : (∑ i,(g i).trace)=0 := by
    simp only [g,Matrix.trace_neg,Finset.sum_neg_distrib]
    rw [Equiv.sum_comp prev (fun i ↦ (ginibreFrameLinearPart (x i)).trace)]
    exact congrArg Neg.neg hRight |>.trans (neg_zero)
  have hB (i : J[l]) : B i=ginibreSpecialLinearFrameBlocks (g i) (h i) := crossoverBulkPhysicalSpecialLinear_eq _ _
  have hSum := sum_trace_ginibreSpecialLinearFrameBlocks g h
  simp only [hLeft,hRight,star_zero,ginibreSpecialLinearFormula,add_zero,sub_zero,smul_zero] at hSum
  have hZero : (GinibreSpecialLinearBlocks.sum (fun i ↦ (B i).map Matrix.trace))=
      ⟨0,0,0,0,0,0⟩ := by simpa only [hB] using hSum
  have hEntry (get : GinibreSpecialLinearBlocks ℂ→ℂ)
      (hg : get ⟨0,0,0,0,0,0⟩=0) :
      ‖get (GinibreSpecialLinearBlocks.sum (fun i ↦ (B i).map Matrix.trace))‖≤0 := by rw [hZero,hg,norm_zero]
  let T₀ := ginibreRingScalarDeterminantTerms a R R₁ V (fun _ ↦ 0) A B
  have hRad := norm_ginibreRingScalarDeterminantLinearTrace_sub_radial_le a ha hG (le_refl ‖G₀⁻¹‖)
    (E:=0) le_rfl R R₁ V (fun _ ↦ 0) A B
    (hEntry GinibreSpecialLinearBlocks.leftMean rfl) (hEntry GinibreSpecialLinearBlocks.rightMean rfl)
    (hEntry GinibreSpecialLinearBlocks.topLeft rfl) (hEntry GinibreSpecialLinearBlocks.topRight rfl)
    (hEntry GinibreSpecialLinearBlocks.bottomLeft rfl) (hEntry GinibreSpecialLinearBlocks.bottomRight rfl)
  let γ := (((k+1:ℕ):ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(R₁ i).trace)
  dsimp only at hRad
  change ‖(G⁻¹*(∑ j,(T₀ j).linear)).trace-γ‖≤_ at hRad
  simp only [Matrix.trace_zero,Finset.sum_const_zero,norm_zero,add_zero,mul_zero] at hRad
  have hRad' : (G⁻¹*(∑ j,(T₀ j).linear)).trace=γ :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hRad (norm_nonneg _)))
  have hAngle := ginibreRingScalarDeterminantLinearTrace_sub_zeroAngle a hG R R₁ V (fun i ↦ (-Complex.I) • Y i) A B
  dsimp only at hAngle
  change (G⁻¹*(∑ j,(T j).linear)).trace-(G⁻¹*(∑ j,(T₀ j).linear)).trace=_ at hAngle
  rw [hRad',ginibreFlatAngularTraceCoefficient_eq_half (k+1) a hG] at hAngle
  simp only [Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum,← mul_assoc,Nat.cast_add,Nat.cast_one] at hAngle
  have hRadial : ((k+1:ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(R₁ i).trace)=γ := by simp [γ]
  rw [hRadial,← hAngle]
  abel

set_option maxHeartbeats 9600000 in
theorem exists_crossoverBulkShiftedScalarDeterminant_quadratic_error_withEnergyBound {δ : ℝ} (hδ : 0<δ) :
    ∃ C H ε : ℝ, 0≤C ∧ 0≤H ∧ 0<ε ∧ ∀ l : ℕ,3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (x : J[l]→HermitianMatrixCoordinates (k+1)) (u : J[l]→ComplexUnitary F) (S Y : J[l]→M)
        (r : J[l]→ℝ) {ρ : ℝ},0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) →
      (∀ i,‖S i-1‖≤r i) → (∀ i,(Y i).IsHermitian) →
      (∀ i,‖Y i‖≤r i ∧ ‖Y ((finRotate (l+1)).symm i)‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      (∀ i,ginibreRingRelativeUnitary u i (finRotate (l+1) i)=crossoverCenterPhysicalAngular Y i) →
      let g := crossoverCenterPhysicalBackward x
      let h := crossoverCenterPhysicalForward x
      let V := crossoverCenterPhysicalAngular Y
      let q := ‖a‖^2
      let R (i : J[l]) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
      let R₁ := crossoverBulkScalarRadialLinear q S Y
      let R₂ := crossoverBulkScalarRadialQuadratic q Y
      let A (i : J[l]) := ginibreSpecialActualBlocks (g i) (h i)
      let B (i : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
      let T := ginibreRingScalarDeterminantTerms a R R₁ V (fun i ↦ (-Complex.I) • Y i) A B
      let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
      let G := G₀ ⊗ₖ (1:P)
      let X₁ := ∑ j,(T j).linear
      let X₂ := ∑ j,(T j).quadratic (crossoverBulkPhysicalTensorLeftQuadratic x j)
        (crossoverBulkPhysicalTensorRightQuadratic Y R₂ j)
      ∃ z : ℂ,(ginibreRingGaugedAugmented g h R u a).det=
          (ginibreRingGaugedAugmentedFlat l (k+1) a).det*Complex.exp z ∧
        ‖z-(((k+1:ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(S i-1).trace)+
          (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(Y i).trace)+
          crossoverEdgeTraceLogCoefficient G X₁ X₂)‖≤C*ρ*∑ i,(r i)^2 ∧
        z.re-((((k+1:ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(S i-1).trace))+
          (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(Y i).trace)).re≤H*∑ i,(r i)^2 := by
  obtain ⟨C,H,ε,hC,hH,hε,hExpand⟩ := exists_crossoverBulkPhysicalDeterminant_quadratic_error_withEnergyBound (k:=k) hδ
    (show (0:ℝ)≤1600 by norm_num)
  refine ⟨C,H,min ε (1/24),hC,hH,lt_min hε (by norm_num),?_⟩
  intro l hl a ha x u S Y r ρ hρ hρε hr hS hHerm hY hxPrev hx hxNext hClose hMatch
    g h V q R R₁ R₂ A B T G₀ G X₁ X₂
  have hq : ‖a‖^2≤1 := by linarith only [ha,hδ]
  have hRad (i : J[l]) : GinibreQuadraticMatrixControl (r i) 1600 (R i)
      (((1-‖a‖^2:ℝ):ℂ) • (1:M)) (R₁ i) (R₂ i) :=
    ginibreRingScalarRadial_quadratic_control hl a hq u S Y hMatch i (hr i).1
      ((hr i).2.trans (hρε.trans (min_le_right _ _))) (hS i) (hY i).1 (hY i).2
  obtain ⟨z,hDet,hErr,hSize⟩ := hExpand l hl a ha x Y R R₁ R₂ r hρ
    (hρε.trans (min_le_left _ _)) hr (fun i ↦ (hY i).1) hxPrev hx hxNext hRad
  change (crossoverLocalGaugedAugmented g h R V a).det=_ at hDet
  have hEdge : V=fun i ↦ ginibreRingRelativeUnitary u i (finRotate (l+1) i) :=
    funext fun i ↦ (hMatch i).symm
  rw [hEdge,crossoverLocalGaugedAugmented_eq] at hDet
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hLinear := trace_crossoverBulkPhysicalLinear_eq_radial_add_angle a
    (le_of_sq_le_sq (by simpa only [one_pow] using hq) zero_le_one) hG x hClose Y R R₁
  dsimp only at hLinear
  change (G⁻¹*X₁).trace=((k+1:ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(R₁ i).trace)+
    (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(Y i).trace) at hLinear
  change ‖z-((G⁻¹*X₁).trace+crossoverEdgeTraceLogCoefficient G X₁ X₂)‖≤C*ρ*∑ i,(r i)^2 at hErr
  change z.re-((G⁻¹*X₁).trace).re≤H*∑ i,(r i)^2 at hSize
  rw [hLinear,show (∑ i,(R₁ i).trace)=∑ i,(S i-1).trace from sum_trace_crossoverBulkScalarRadialLinear q S Y hHerm] at hErr hSize
  exact ⟨z,hDet,hErr,hSize⟩

set_option maxHeartbeats 9600000 in
theorem exists_crossoverBulkShiftedScalarDeterminant_quadratic_error {δ : ℝ} (hδ : 0<δ) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧ ∀ l : ℕ,3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ∀ (x : J[l]→HermitianMatrixCoordinates (k+1)) (u : J[l]→ComplexUnitary F) (S Y : J[l]→M)
        (r : J[l]→ℝ) {ρ : ℝ},0≤ρ → ρ≤ε → (∀ i,0≤r i ∧ r i≤ρ) →
      (∀ i,‖S i-1‖≤r i) → (∀ i,(Y i).IsHermitian) →
      (∀ i,‖Y i‖≤r i ∧ ‖Y ((finRotate (l+1)).symm i)‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      (∀ i,ginibreRingRelativeUnitary u i (finRotate (l+1) i)=crossoverCenterPhysicalAngular Y i) →
      let g := crossoverCenterPhysicalBackward x
      let h := crossoverCenterPhysicalForward x
      let V := crossoverCenterPhysicalAngular Y
      let q := ‖a‖^2
      let R (i : J[l]) := S i-ginibreRingRadialShift (fun _ ↦ a) u i
      let R₁ := crossoverBulkScalarRadialLinear q S Y
      let R₂ := crossoverBulkScalarRadialQuadratic q Y
      let A (i : J[l]) := ginibreSpecialActualBlocks (g i) (h i)
      let B (i : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm i)) (x i)
      let T := ginibreRingScalarDeterminantTerms a R R₁ V (fun i ↦ (-Complex.I) • Y i) A B
      let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a
      let G := G₀ ⊗ₖ (1:P)
      let X₁ := ∑ j,(T j).linear
      let X₂ := ∑ j,(T j).quadratic (crossoverBulkPhysicalTensorLeftQuadratic x j)
        (crossoverBulkPhysicalTensorRightQuadratic Y R₂ j)
      ∃ z : ℂ,(ginibreRingGaugedAugmented g h R u a).det=
          (ginibreRingGaugedAugmentedFlat l (k+1) a).det*Complex.exp z ∧
        ‖z-(((k+1:ℂ)*G₀⁻¹ (.inl 0) (.inl 0))*(∑ i,(S i-1).trace)+
          (((k+1:ℂ)/2)*(-Complex.I))*(∑ i,(Y i).trace)+
          crossoverEdgeTraceLogCoefficient G X₁ X₂)‖≤C*ρ*∑ i,(r i)^2 := by
  obtain ⟨C,H,ε,hC,_,hε,hExpand⟩ := exists_crossoverBulkShiftedScalarDeterminant_quadratic_error_withEnergyBound
    (k:=k) hδ
  refine ⟨C,ε,hC,hε,?_⟩
  intro l hl a ha x u S Y r ρ hρ hρε hr hS hYh hY hxp hx hxn hClose hRel g h V q R R₁ R₂ A B T G₀ G X₁ X₂
  obtain ⟨z,hz,hErr,_⟩ := hExpand l hl a ha x u S Y r hρ hρε hr hS hYh hY hxp hx hxn hClose hRel
  exact ⟨z,hz,hErr⟩

end NHBandPoisson
