module

public import NHBandPoisson.GinibreWeightedHaarFrameIntegral
public import NHBandPoisson.GinibreOutsideChartFrameIntegral
public import NHBandPoisson.SchurFlagHaarBlockRank

/-! The real-coefficient cone tail bound controls the actual Haar
frame after the reciprocal covariance is included. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal ComplexOrder BigOperators

namespace NHBandPoisson

variable {k l m : ℕ}
local notation "R" => Fin k⊕Fin m
local notation "I" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "F" => I→M

def ginibreFrameDeterminantsNonzero (A : F) : Prop :=
  ∀ i,(A i).det.re≠0 ∧ (frameMassThreePointAverage (finRotate (l+1)) A i).det.re≠0

theorem ginibreFrameDeterminantsNonzero_of_posDef (A : F)
    (hA : ∀ i,(A i).PosDef) : ginibreFrameDeterminantsNonzero A :=
  fun i ↦ ⟨(Complex.pos_iff.mp (hA i).det_pos).1.ne',
    (Complex.pos_iff.mp (frameMassThreePointAverage_posDef (finRotate (l+1)) A hA i).det_pos).1.ne'⟩

theorem measurableSet_ginibreFrameDeterminantsNonzero :
    MeasurableSet {A : F | ginibreFrameDeterminantsNonzero A} := by
  change MeasurableSet {A : F | ∀ i,(A i).det.re≠0 ∧
    (frameMassThreePointAverage (finRotate (l+1)) A i).det.re≠0}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hDet : Continuous (fun X : M ↦ X.det.re) := Complex.continuous_re.comp continuous_id.matrix_det
  have hAvg : Measurable (fun A : F ↦ frameMassThreePointAverage (finRotate (l+1)) A i) := by
    apply Measurable.of_eval_matrix
    intro a b
    have hEntry (j : I) : Measurable (fun A : F ↦ A j a b) :=
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_pi_apply j))
    change Measurable (fun A : F ↦ (1/3:ℂ)*
      (A ((finRotate (l+1)).symm i) a b+A i a b+A (finRotate (l+1) i) a b))
    exact (((hEntry _).add (hEntry i)).add (hEntry _)).const_mul _
  simp only [Set.setOf_and]
  exact ((measurableSet_eq_fun (hDet.measurable.comp (measurable_pi_apply i)) measurable_const).compl).inter
    ((measurableSet_eq_fun (hDet.measurable.comp hAvg) measurable_const).compl)

theorem ginibreFrameAction_conjTranspose_mul (T : M) (hT : T.det≠0) (A : F) :
    let B (i : I) := Tᴴ*A i*T
    (ginibreFrameDeterminantsNonzero B↔ginibreFrameDeterminantsNonzero A) ∧
      (ginibreFrameDeterminantsNonzero A→ginibreCyclicFrameAction B=ginibreCyclicFrameAction A) := by
  intro B
  let e := finRotate (l+1)
  let K := ‖T.det‖^2
  have hK : 0<K := sq_pos_of_pos (norm_pos_iff.mpr hT)
  have hAvg (i : I) : frameMassThreePointAverage e B i=Tᴴ*frameMassThreePointAverage e A i*T := by
    simp only [e,B,frameMassThreePointAverage,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  have hB (i : I) : (B i).det.re=K*(A i).det.re := det_re_conjTranspose_mul_right T (A i)
  have hC (i : I) : (frameMassThreePointAverage e B i).det.re=K*(frameMassThreePointAverage e A i).det.re := by
    rw [hAvg,det_re_conjTranspose_mul_right]
  constructor
  · unfold ginibreFrameDeterminantsNonzero
    change (∀ i,(B i).det.re≠0 ∧ (frameMassThreePointAverage e B i).det.re≠0)↔_
    simp only [hB,hC,mul_ne_zero_iff]
    constructor
    · intro h i
      exact ⟨(h i).1.2,(h i).2.2⟩
    · intro h i
      exact ⟨⟨hK.ne',(h i).1⟩,⟨hK.ne',(h i).2⟩⟩
  · intro hA
    unfold ginibreCyclicFrameAction frameMassAction
    apply Finset.sum_congr rfl
    intro i _
    change Real.log (frameMassThreePointAverage e B i).det.re-Real.log (B i).det.re=_
    rw [hB,hC,Real.log_mul hK.ne' (hA i).1,Real.log_mul hK.ne' (hA i).2,add_sub_add_left_eq_sub]

def ginibreHaarFrameActionWeight (t s : ℝ) (A : F) : ℝ≥0∞ := by
  classical
  exact if ginibreFrameDeterminantsNonzero A ∧ t≤ginibreCyclicFrameAction A then
    ENNReal.ofReal (Real.exp (s*ginibreCyclicFrameAction A)) else 0

theorem measurable_ginibreHaarFrameActionWeight (t s : ℝ) :
    Measurable (ginibreHaarFrameActionWeight (k:=k) (l:=l) t s) := by
  classical
  let G := ginibreCyclicFrameAction (k:=k) (n:=l)
  let S : Set F := {A | ginibreFrameDeterminantsNonzero A}∩{A | t≤G A}
  have hG : Measurable G := measurable_ginibreCyclicFrameAction k l
  have hS : MeasurableSet S := measurableSet_ginibreFrameDeterminantsNonzero.inter
    (measurableSet_le measurable_const hG)
  change Measurable (fun A : F ↦ if A∈S then ENNReal.ofReal (Real.exp (s*G A)) else 0)
  exact Measurable.ite hS ((hG.const_mul s).exp.ennreal_ofReal) measurable_const


theorem ginibreHaarFrameActionWeight_conjTranspose_mul (t s : ℝ) (T : M) (hT : T.det≠0) (A : F) :
    ginibreHaarFrameActionWeight t s (fun i ↦ Tᴴ*A i*T)=ginibreHaarFrameActionWeight t s A := by
  obtain ⟨hG,hAction⟩ := ginibreFrameAction_conjTranspose_mul T hT A
  unfold ginibreHaarFrameActionWeight
  rw [hG]
  by_cases h : ginibreFrameDeterminantsNonzero A
  · rw [hAction h]
  · simp only [h,false_and,ite_false]

set_option maxHeartbeats 2600000 in
theorem lintegral_schurFlagHaarCovarianceReciprocal_actionCut_eq_simplex
    (p : ℕ) (d : R≃Site (k+p) (l+1)) (hL : 3≤l+1) (hW : 0<k+p) (t α : ℝ) :
    let W := k+p
    let N := W*(l+1)
    let C := (complexWishartDensityConstant k p)^(l+1)*
      (complexWishartDensityConstant k (N-k))⁻¹
    let G (u : ComplexUnitary R) := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
    (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*
      (if t≤G u then ENNReal.ofReal (Real.exp (((W:ℝ)-α)*G u)) else 0)
        ∂complexUnitaryHaar R)=
      C*ginibreConeSimplexPartition (fun A : F ↦
        if t≤ginibreCyclicFrameAction A then
          ENNReal.ofReal (Real.exp (-α*ginibreCyclicFrameAction A)) else 0) := by
  intro W N C G
  let g := ginibreHaarFrameActionWeight (k:=k) (l:=l) t ((W:ℝ)-α)
  let A₀ (u : ComplexUnitary R) := fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
  let K (A : F) := if t≤ginibreCyclicFrameAction A then ENNReal.ofReal
    (Real.exp (-α*ginibreCyclicFrameAction A)) else 0
  have hG : ∀ᵐ u ∂complexUnitaryHaar R, g (A₀ u)=
      if t≤G u then ENNReal.ofReal (Real.exp (((W:ℝ)-α)*G u)) else 0 := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k p)] with u hu
    have he : ginibreCyclicFrameAction (A₀ u)=G u := by
      unfold ginibreCyclicFrameAction frameMassAction G schurFlagRingFrameAction
      simp only [schurFlagRingBlockCovariance_eq_threePointAverage hL,A₀]
    have hD : ginibreFrameDeterminantsNonzero (A₀ u) :=
      ginibreFrameDeterminantsNonzero_of_posDef (A₀ u) hu
    unfold g ginibreHaarFrameActionWeight
    by_cases ht : t≤G u
    · rw [ite_eq_left ⟨hD,he.symm ▸ ht⟩,ite_eq_left ht,he]
    · rw [ite_eq_right (fun h ↦ ht (he ▸ h.2)),ite_eq_right ht]
  have hKG (A : F) (hA : ∀ i,(A i).PosDef) : schurFlagConeActionWeight W A*g A=K A := by
    unfold g ginibreHaarFrameActionWeight K schurFlagConeActionWeight
    simp only [ginibreFrameDeterminantsNonzero_of_posDef A hA,true_and]
    by_cases h : t≤ginibreCyclicFrameAction A
    · rw [ite_eq_left h,ite_eq_left h,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 2
      unfold ginibreCyclicFrameAction
      ring
    · rw [ite_eq_right h,ite_eq_right h,mul_zero]
  have h := lintegral_schurFlagHaarCovarianceReciprocal_weighted_eq_simplex p d hL g
    (measurable_ginibreHaarFrameActionWeight t ((W:ℝ)-α))
    (ginibreHaarFrameActionWeight_conjTranspose_mul t ((W:ℝ)-α))
  have hH : (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*
        (if t≤G u then ENNReal.ofReal (Real.exp (((W:ℝ)-α)*G u)) else 0) ∂complexUnitaryHaar R)=
      ∫⁻ u,schurFlagHaarCovarianceReciprocal d u*g (A₀ u) ∂complexUnitaryHaar R := by
    apply lintegral_congr_ae
    filter_upwards [hG] with u hu
    exact congrArg (schurFlagHaarCovarianceReciprocal d u*·) hu.symm
  rw [hH,h]
  congr 1
  unfold ginibreConeSimplexPartition ginibreConeTupleDensity
  apply lintegral_congr
  intro x
  let A : F := fun i ↦ hermitianMatrixOfCoordinates (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) x i)
  let h := ∏ i, hermitianConeWeight (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) x i)
  change h*(schurFlagConeActionWeight W A*g A)=h*K A
  by_cases hA : ∀ i,(A i).PosDef
  · rw [hKG A hA]
  · push Not at hA
    obtain ⟨i,hi⟩ := hA
    have hZero : hermitianConeWeight (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) x i)=0 := by
      simp only [hermitianConeWeight,A,hi,ite_false]
    unfold h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hZero,zero_mul,zero_mul]


theorem exists_lintegral_ginibreHaarFrameActionCut_le {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ (W₀ : ℕ) (C : ℝ), 0<W₀ ∧ 0≤C ∧
      ∀ {l p m : ℕ}, 3≤l+1 → W₀≤k+p →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+p) (l+1)) {q v : ℝ},
      0≤q → q≤1-δ → v≤((k+p:ℕ):ℝ) → ∀ t : ℝ,
      let W := k+p
      let N := W*(l+1)
      let G (u : ComplexUnitary (Fin k⊕Fin m)) := schurFlagRingFrameAction d (schurFlagUnitaryColumns u)
      (∫⁻ u,schurFlagHaarCovarianceReciprocal d u*
        (if t≤G u then ENNReal.ofReal (Real.exp (v*q*G u)) else 0) ∂complexUnitaryHaar (Fin k⊕Fin m))≤
        ((complexWishartDensityConstant k p)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹)*
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) W*
            Real.exp (-(δ/2)*t*(W:ℝ)+C*(l+1:ℝ))) := by
  obtain ⟨W₀,C,hW₀,hC,H⟩ := exists_ginibreConeSimplexPartition_actionCut_le k hδ
  refine ⟨W₀,C,hW₀,hC,?_⟩
  intro l p m hL hW d q v hq hBulk hv t W N G
  let α := (W:ℝ)-v*q
  have hW' : 0<W := hW₀.trans_le hW
  have hα : δ*W≤α := by
    have h1 := mul_le_mul_of_nonneg_right hv hq
    have h2 := mul_le_mul_of_nonneg_left hBulk (Nat.cast_nonneg (α:=ℝ) W)
    unfold α
    nlinarith only [h1,h2]
  have hEq := lintegral_schurFlagHaarCovarianceReciprocal_actionCut_eq_simplex p d hL hW' t α
  have hU : (W:ℝ)-α=v*q := by unfold α; ring
  dsimp only at hEq
  change _≤_
  rw [hU] at hEq
  rw [hEq]
  exact mul_le_mul' le_rfl (H hW t α hα)

end NHBandPoisson
