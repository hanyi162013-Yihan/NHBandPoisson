module

public import NHBandPoisson.CrossoverArcSchurOrdinaryNoncritical
public import NHBandPoisson.CrossoverArcSpatialDerivative
public import NHBandPoisson.CrossoverArcCompanionDensity

/-! At zero mark the Schur guard removes only a null ordinary
derivative event or a point where the spatial border already vanishes. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R

theorem ae_haarFlag_firstColumn_ne_zero :
    ∀ᵐ u ∂complexUnitaryHaar R, ∀ i : R,u.val i (Sum.inl 0)≠0 := by
  let E (i : R) : Fin 1 ↪ R := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim _ _⟩
  filter_upwards [ae_haarFlag_rowPivots_ne_zero E] with u hu
  intro i
  have h := hu i
  rw [Matrix.det_fin_one] at h
  exact h

set_option maxHeartbeats 4300000 in
theorem crossoverRingArcSpatialCompanionIntegral_zero_true_eq_false
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) {ε : ℂ} (hε : ε≠0)
    (b : ℂ→ℂ) (ψ : ℂ→ℝ≥0∞) :
    crossoverRingArcSpatialCompanionIntegral h hm A a ε 0 b ψ true=
      crossoverRingArcSpatialCompanionIntegral h hm A a ε 0 b ψ false := by
  let d := schurFlagRingLayout h hm
  let S := schurFlagReindexedRingSupport d
  let q := schurFlagRingPivots d (by omega : 1≤1+k)
  let γ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
  have hγ : 0<γ := by dsimp only [γ]; positivity
  unfold crossoverRingArcSpatialCompanionIntegral
  apply congrArg (fun t : ℝ≥0∞ ↦ ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1)*t)
  apply lintegral_congr
  intro e
  let z := e/ε
  let β := crossoverRingArcSpatialSite A a ε z ∘ d
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_firstColumn_ne_zero (m:=m),
    ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu hPivots
  refine congrArg (fun t : ℝ≥0∞ ↦ crossoverArcSchurSpatialPinDensity d q γ β u*t) ?_
  apply lintegral_congr_ae
  filter_upwards [ae_crossoverArcSpatialRegressedMatrix_coeff_one_ne_zero d q hγ β u hu] with x hx
  let X := crossoverRankOneSpatialRegressedMatrix d q β u x
  let Y := X-Matrix.diagonal β
  let Z := X+Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε z ∘ d)
  let p := crossoverRingArcPencilPolynomial A (X.submatrix d.symm d.symm) a ε
  let r := crossoverArcOrdinaryPencil ε (Z.submatrix d.symm d.symm)
  let P := Matrix.diagonal (fun i : R ↦ if (d i).1∈A then (1:ℂ) else 0)
  let V (i : R) := (if (d i).1∈A then (1:ℂ) else 0)*u.val i (Sum.inl 0)
  let B := crossoverRankOneSpatialBorder d q β β u V x
  have hOrd : r.derivative.eval z≠0 := by
    rw [show r.derivative.eval z=(-1:ℂ)^(Fintype.card (Site (1+k) (l+1)))*(Y.charpoly.coeff 1*ε) from
      derivative_eval_crossoverArcOrdinaryPencil_spatial d A a ε z X]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hx hε)
  simp only [true_and,Bool.false_eq_true,false_and,ite_false,mul_zero,zero_mul,neg_zero,
    Complex.exp_zero,one_mul,add_zero]
  change (if p.derivative.eval z=0 ∨ r.derivative.eval z=0 then 0
    else ψ z*ENNReal.ofReal (‖B‖^2))=ψ z*ENNReal.ofReal (‖B‖^2)
  simp only [hOrd,or_false]
  split_ifs with hp
  · have hCols := crossoverRankOneSpatialRegressedMatrix_mul_columns d q β u x hPivots
    have hPin (i : R) : (Y*u.val) i (Sum.inl 0)=0 := by
      have h := congrArg (fun Q : Matrix R (Fin 1) ℂ ↦ Q i 0) hCols
      have he : (X*u.val) i (Sum.inl 0)=(Matrix.diagonal β*u.val) i (Sum.inl 0) := by
        simpa only [X,schurFlagUnitaryColumns,Matrix.submatrix_apply,Matrix.mul_apply,id_eq] using h
      unfold Y
      rw [Matrix.sub_mul,Matrix.sub_apply,he,sub_self]
    have hU : u.val.det≠0 := norm_ne_zero_iff.mp (by rw [norm_det_complexUnitary_eq_one]; norm_num)
    have h := derivative_eval_crossoverRingArcPencilPolynomial_spatial_mul_frameDet
      d A a ε z X u.val hPin hU
    change p.derivative.eval z*u.val.det=
      -ε*(crossoverArcPinnedOutputMatrix Y P u.val (Sum.inl 0) ε 0).det at h
    have hBorder : (crossoverArcPinnedOutputMatrix Y P u.val (Sum.inl 0) ε 0).det=B := by
      unfold crossoverArcPinnedOutputMatrix B crossoverRankOneSpatialBorder
      simp only [mul_zero,zero_smul,sub_zero]
      congr 2
      funext i
      simp [P,V,Matrix.diagonal_mul]
    rw [hp,zero_mul,hBorder] at h
    have hB := (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr hε)
    simp [hB]
  · rfl

theorem lintegral_crossoverRingArcGaugedCompanion_zero_eq_density
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (A : Finset J) (a : J→ℂ) {ε : ℂ} (hε : ε≠0)
    (b : ℂ→ℂ) (hb : Measurable b) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ)
    (hTop : ∀ z,ψ z≠⊤) :
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε 0 b ψ (X,z)) ∂matrixLaw (1+k) (l+1))=
      ∫⁻ z : ℂ,ψ z*crossoverRingArcSpatialCompanionDensity h hm A a ε z 0 b := by
  rw [lintegral_crossoverRingArcGaugedCompanion_eq_spatialSchur h hm A a hε 0 b hb ψ hψ,
    crossoverRingArcSpatialCompanionIntegral_zero_true_eq_false h hm A a hε b ψ,
    crossoverRingArcSpatialCompanionIntegral_false_eq_density h hm A a hε 0 b ψ hTop]

end NHBandPoisson
