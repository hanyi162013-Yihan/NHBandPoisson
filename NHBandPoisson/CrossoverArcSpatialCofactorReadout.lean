module

public import NHBandPoisson.CrossoverArcOrdinarySchurCofactorMoments
public import NHBandPoisson.CrossoverRankOneSpatialCofactorMoment

/-! In a spatial Schur pin, the recovered ordinary cofactor ratio is
the spatially pinned bordered determinant ratio. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)

theorem norm_crossoverArcUnitBorder_eq_complement (A : Matrix R R ℂ) (u : U) :
    ‖((A*u.val).updateCol (Sum.inl 0) (u.val.col (Sum.inl 0))).det‖=
      ‖((schurFlagComplementColumns u)ᴴ*A*schurFlagComplementColumns u).det‖ := by
  let j : R := Sum.inl 0
  let B := (A*u.val).updateCol j (u.val.col j)
  let H := u.valᴴ*A*u.val
  have hB : u.valᴴ*B=H.updateCol j (Pi.single j 1) := by
    change u.valᴴ*(A*u.val).updateCol j (u.val.col j)=_
    rw [Matrix.mul_updateCol,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,
      complexUnitary_conjTranspose_mul,Matrix.one_mulVec,← Matrix.mul_assoc]
  have hBlock : H.updateCol j (Pi.single j 1)=
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) H.toBlocks₁₂ 0 H.toBlocks₂₂ := by
    ext i t
    rcases t with a|t
    · have ha : a=0 := Subsingleton.elim _ _
      subst a
      rcases i with b|i
      · have hb : b=0 := Subsingleton.elim _ _
        subst b
        simp [j]
      · simp [j]
    · rcases i with a|i
      · simp [j,Matrix.toBlocks₁₂]
      · simp [j,Matrix.toBlocks₂₂]
  have hNorm : ‖u.valᴴ.det‖=1 := by
    rw [Matrix.det_conjTranspose,Complex.star_def,Complex.norm_conj]
    exact norm_det_complexUnitary_eq_one u
  change ‖B.det‖=_
  rw [← one_mul ‖B.det‖,← hNorm,← norm_mul,← Matrix.det_mul,hB,hBlock,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,schurFlagComplementColumns_compress]

variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

theorem crossoverArcOrdinaryPinCofactorRatio_eq_spatialBorder
    (b : R→ℂ) (u : U) (x : Y) (g : I→ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let A := crossoverRankOneSpatialRegressedMatrix d q b u x-Matrix.diagonal b
    crossoverArcOrdinaryPinCofactorRatio (A.submatrix d.symm d.symm) g=
      crossoverRankOneSpatialBorder d q b b u (fun i ↦ g (d i)*u.val i (Sum.inl 0)) x/
        crossoverRankOneSpatialBorder d q b b u (u.val.col (Sum.inl 0)) x := by
  intro A
  have hU : u.val.det≠0 := by
    have h := congrArg Matrix.det (complexUnitary_mul_conjTranspose u)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact fun hz ↦ zero_ne_one (by simpa only [hz,zero_mul] using h)
  have hPin (i : R) : (A*u.val) i (Sum.inl 0)=0 := by
    have hr := congrArg (fun Q : Matrix R (Fin 1) ℂ ↦ Q i 0)
      (crossoverRankOneSpatialRegressedMatrix_mul_columns d q b u x hu)
    have hEq : (crossoverRankOneSpatialRegressedMatrix d q b u x*u.val) i (Sum.inl 0)=
        (Matrix.diagonal b*u.val) i (Sum.inl 0) := by
      simpa only [schurFlagUnitaryColumns,Matrix.submatrix_apply,Matrix.mul_apply,id_eq] using hr
    unfold A
    rw [Matrix.sub_mul,Matrix.sub_apply,hEq,sub_self]
  rw [crossoverArcOrdinaryPinCofactorRatio_eq_reindexed_bordered d A u.val (Sum.inl 0)
    g hU hPin]
  unfold crossoverArcPinnedCofactor crossoverRankOneSpatialBorder
  rw [Matrix.one_mul]
  simp [A,Matrix.diagonal_mul,Function.comp_apply]
  rfl

theorem crossoverArcSpatialCofactor_product_le_border
    (b : R→ℂ) (u : U) (x : Y) (f g : I→ℂ)
    (hu : ∀ i,(schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding S q)
      (schurFlagUnitaryColumns u) i).det≠0) :
    let A := crossoverRankOneSpatialRegressedMatrix d q b u x-Matrix.diagonal b
    let C (r : I→ℂ) := crossoverArcOrdinaryPinCofactorRatio (A.submatrix d.symm d.symm) r
    let B (r : I→ℂ) := crossoverRankOneSpatialBorder d q b b u (fun i ↦ r (d i)*u.val i (Sum.inl 0)) x
    ENNReal.ofReal (‖((schurFlagComplementColumns u)ᴴ*A*schurFlagComplementColumns u).det‖^2)*
        ENNReal.ofReal (‖C f‖*‖C g‖) ≤ ENNReal.ofReal (‖B f‖*‖B g‖) := by
  intro A C B
  let D := crossoverRankOneSpatialBorder d q b b u (u.val.col (Sum.inl 0)) x
  have hD : ‖D‖=‖((schurFlagComplementColumns u)ᴴ*A*schurFlagComplementColumns u).det‖ :=
    norm_crossoverArcUnitBorder_eq_complement A u
  have hC (r : I→ℂ) : C r=B r/D :=
    crossoverArcOrdinaryPinCofactorRatio_eq_spatialBorder d q b u x r hu
  rw [← hD,hC f,hC g]
  by_cases h0 : D=0
  · simp [h0]
  · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_div,norm_div]
    field_simp [norm_ne_zero_iff.mpr h0]
    exact le_rfl

end NHBandPoisson
