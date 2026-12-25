module

public import NHBandPoisson.CrossoverArcCompanionSpatialFrame
public import NHBandPoisson.CrossoverArcSpatialSchurReadout

/-! The actual tilted companion root moment is a spatial Schur
integral of the squared mixed border. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "I" => Site (1+k) (l+1)
local notation "J" => Fin (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R

theorem continuous_crossoverRingArcOrdinaryOffset {W L : ℕ}
    (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ) :
    Continuous (crossoverRingArcOrdinaryOffset (W:=W) A a ε) := by
  let S := A.product (Finset.univ : Finset (Fin W))
  have h : crossoverRingArcOrdinaryOffset (W:=W) A a ε=
      crossoverArcOrdinaryPinOffset S S (fun _ ↦ 0) (fun i ↦ -a i.1) ε 0 1 :=
    funext (crossoverRingArcOrdinaryOffset_eq_restriction A a ε)
  rw [h]
  exact continuous_crossoverArcOrdinaryPinOffset S S _ _ _ _ _

theorem measurable_crossoverRingArcOrdinaryCompanionReadout
    (A : Finset J) (a : J→ℂ) (ε w : ℂ) (b : ℂ→ℂ) (hb : Measurable b)
    (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) :
    Measurable (crossoverRingArcOrdinaryCompanionReadout (W:=1+k) A a ε w b ψ) := by
  let T (p : M × ℂ) := (p.1-Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε p.2),p.2)
  have hT : Measurable T :=
    ((continuous_fst.sub ((continuous_crossoverRingArcOrdinaryOffset (W:=1+k) A a ε).matrix_diagonal.comp
      continuous_snd)).prodMk continuous_snd).measurable
  let D (p : M × ℂ) := (crossoverRingArcPencilPolynomial A p.1 a ε).derivative.eval p.2
  have hD : Measurable D :=
    (continuous_eval_derivative_crossoverRingArcPencil A a ε).measurable.comp measurable_swap
  let Q (p : M × ℂ) := (crossoverArcOrdinaryPencil ε p.1).derivative.eval p.2
  have hQ : Measurable Q := by
    unfold Q
    simp only [crossoverArcOrdinaryPencil_eq_fullArc]
    exact (continuous_eval_derivative_crossoverRingArcPencil Finset.univ (fun _ ↦ 0) ε).measurable.comp
      measurable_swap
  have hN := (measurable_crossoverRingArcCompanionQuotient (W:=1+k) A a ε w).comp hT
  have hE : Measurable (fun p : M × ℂ ↦ Complex.exp (-w*conj (b p.2))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_conj.measurable.comp (hb.comp measurable_snd)).const_mul _)
  change Measurable (fun p : M × ℂ ↦ if D (T p)=0 then (0:ℝ≥0∞) else _)
  exact measurable_const.ite (measurableSet_eq_fun (hD.comp hT) measurable_const)
    ((hψ.comp measurable_snd).mul ((hE.mul (hN.div hQ)).norm.pow_const 2).ennreal_ofReal)

def crossoverRingArcSpatialCompanionIntegral
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) (ε w : ℂ) (b : ℂ→ℂ) (ψ : ℂ→ℝ≥0∞) (guard : Bool) : ℝ≥0∞ :=
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  let β (e : ℂ) := crossoverRingArcSpatialSite A a ε (e/ε) ∘ d
  let B (e : ℂ) (i : R) := β e i+(ε*w)*(if (d i).1∈A then 1 else 0)
  let V (u : U) (i : R) := (if (d i).1∈A then 1 else 0)*u.val i (Sum.inl 0)
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*
    ∫⁻ e : ℂ,∫⁻ u : U,crossoverArcSchurSpatialPinDensity d q γ (β e) u*
      ∫⁻ x : SchurFlagSplitRows S q,
        let z := e/ε
        let X := crossoverRankOneSpatialRegressedMatrix d q (β e) u x
        let Z := X+Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε z ∘ d)
        let p := crossoverRingArcPencilPolynomial A (X.submatrix d.symm d.symm) a ε
        let r := crossoverArcOrdinaryPencil ε (Z.submatrix d.symm d.symm)
        if guard=true ∧ (p.derivative.eval z=0 ∨ r.derivative.eval z=0) then 0 else
          ψ z*ENNReal.ofReal (‖Complex.exp (-w*conj (b z))*
            crossoverRankOneSpatialBorder d q (β e) (B e) u (V u) x‖^2)
      ∂schurFlagRegressionSampleLaw S q γ ∂complexUnitaryHaar R

set_option maxHeartbeats 5800000 in
theorem lintegral_crossoverRingArcGaugedCompanion_eq_spatialSchur
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) {ε : ℂ} (hε : ε≠0) (w : ℂ)
    (b : ℂ→ℂ) (hb : Measurable b) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε w b ψ (X,z)) ∂matrixLaw (1+k) (l+1))=
      crossoverRingArcSpatialCompanionIntegral h hm A a ε w b ψ true := by
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let δ := crossoverRingArcOrdinaryOffset (W:=1+k) A a ε
  let F := crossoverRingArcOrdinaryCompanionReadout (W:=1+k) A a ε w b ψ
  have hδ (i : I) : Measurable (fun z ↦ δ z i) :=
    ((continuous_apply i).comp (continuous_crossoverRingArcOrdinaryOffset A a ε)).measurable
  have hF : Measurable F := measurable_crossoverRingArcOrdinaryCompanionReadout A a ε w b hb ψ hψ
  rw [lintegral_crossoverRingArcGaugedCompanion_eq_ordinary (by omega : 0<1+k) A a hε w b hb ψ hψ]
  refine (lintegral_crossoverArcOrdinaryRootSum_with_diagLikelihood_eq_spatialSchur h hm hε δ hδ F hF).trans ?_
  unfold crossoverRingArcSpatialCompanionIntegral
  apply congrArg (fun t : ℝ≥0∞ ↦ ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*t)
  apply lintegral_congr
  intro e
  let z := e/ε
  let β := crossoverRingArcSpatialSite A a ε z ∘ d
  have hβ : (fun i : R ↦ e-δ z (d i))=β := by
    funext i
    have hh := crossoverRingArcOrdinaryOffset_add_spatialSite A a ε z (d i)
    change δ z (d i)+β i=ε*z at hh
    unfold z at hh
    rw [mul_comm ε,div_mul_cancel₀ e hε] at hh
    linear_combination -hh
  have hβ' : (fun i : R ↦ e-δ (e/ε) ((schurFlagRingLayout h hm) i))=
      crossoverRingArcSpatialSite A a ε (e/ε) ∘ schurFlagRingLayout h hm := hβ
  dsimp only
  rw [hβ']
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  refine congrArg (fun t : ℝ≥0∞ ↦ crossoverArcSchurSpatialPinDensity d q
    (6*(((1+k:ℕ):ℝ≥0)))⁻¹ β u*t) ?_
  apply lintegral_congr
  intro x
  let X := crossoverRankOneSpatialRegressedMatrix d q β u x
  let Z := X+Matrix.diagonal (δ z ∘ d)
  let Y := X-Matrix.diagonal β
  let P := Matrix.diagonal (fun i : R ↦ if (d i).1∈A then (1:ℂ) else 0)
  let B (i : R) := β i+(ε*w)*(if (d i).1∈A then 1 else 0)
  let V (i : R) := (if (d i).1∈A then 1 else 0)*u.val i (Sum.inl 0)
  have hCols := crossoverRankOneSpatialRegressedMatrix_mul_columns d q β u x hu
  have hPin (i : R) : (Y*u.val) i (Sum.inl 0)=0 := by
    have hv := congrArg (fun Q : Matrix R (Fin 1) ℂ ↦ Q i 0) hCols
    have he : (X*u.val) i (Sum.inl 0)=(Matrix.diagonal β*u.val) i (Sum.inl 0) := by
      simpa only [X,schurFlagUnitaryColumns,Matrix.submatrix_apply,Matrix.mul_apply,id_eq] using hv
    unfold Y
    rw [Matrix.sub_mul,Matrix.sub_apply,he,sub_self]
  have hComp : (schurFlagComplementColumns u)ᴴ*Z*schurFlagComplementColumns u-
      e • (1:Matrix (Fin m) (Fin m) ℂ)=
      (schurFlagComplementColumns u)ᴴ*Y*schurFlagComplementColumns u := by
    have hEq : Z-e • (1:Matrix R R ℂ)=Y := by
      have he : Matrix.diagonal (δ z ∘ d)+Matrix.diagonal β=e • (1:Matrix R R ℂ) := by
        ext i j
        by_cases hij : i=j
        · subst j
          simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq,
            smul_eq_mul,mul_one,Function.comp_apply]
          have hh := congrFun hβ i
          linear_combination -hh
        · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
      unfold Z Y
      rw [← he]
      abel
    have hGram := schurFlagComplementColumns_compress u (1:Matrix R R ℂ)
    simp only [Matrix.mul_one,complexUnitary_conjTranspose_mul] at hGram
    have hOne : (1:Matrix R R ℂ).toBlocks₂₂=(1:Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      simp [Matrix.toBlocks₂₂,Matrix.one_apply]
    rw [← hEq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      ← hGram,hOne]
  have hBorder : (crossoverArcPinnedOutputMatrix Y P u.val (Sum.inl 0) ε w).det=
      crossoverRankOneSpatialBorder d q β B u V x := by
    have he : Y-(ε*w) • P=X-Matrix.diagonal B := by
      ext i j
      by_cases hij : i=j
      · subst j
        by_cases hi : (d i).1∈A <;> simp [Y,B,P,Matrix.sub_apply,Matrix.smul_apply,hi] <;> ring
      · simp [Y,B,P,Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ hij]
    unfold crossoverArcPinnedOutputMatrix crossoverRankOneSpatialBorder
    rw [he]
    congr 2
    funext i
    simp [P,V,Matrix.diagonal_mul]
  change ENNReal.ofReal (‖((schurFlagComplementColumns u)ᴴ*Z*schurFlagComplementColumns u-
    e • (1:Matrix (Fin m) (Fin m) ℂ)).det‖^2)*F (Z.submatrix d.symm d.symm,z)=_
  rw [hComp]
  have hMark := crossoverRingArcOrdinaryCompanionReadout_spatial_detTilt d A a hε z w b ψ X u hPin
  dsimp only at hMark
  change _= (if _ then 0 else ψ z*ENNReal.ofReal (‖Complex.exp (-w*conj (b z))*
    (crossoverArcPinnedOutputMatrix Y P u.val (Sum.inl 0) ε w).det‖^2)) at hMark
  rw [hBorder] at hMark
  simpa only [true_and] using hMark

theorem crossoverRingArcSpatialCompanionIntegral_true_le_false
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) (ε w : ℂ) (b : ℂ→ℂ) (ψ : ℂ→ℝ≥0∞) :
    crossoverRingArcSpatialCompanionIntegral h hm A a ε w b ψ true≤
      crossoverRingArcSpatialCompanionIntegral h hm A a ε w b ψ false := by
  unfold crossoverRingArcSpatialCompanionIntegral
  refine mul_le_mul' le_rfl (lintegral_mono fun e ↦ lintegral_mono fun u ↦
    mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_))
  simp only [Bool.false_eq_true,false_and,ite_false,true_and]
  split_ifs <;> simp

end NHBandPoisson
