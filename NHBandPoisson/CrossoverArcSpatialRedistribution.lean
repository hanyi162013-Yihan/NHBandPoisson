module

public import NHBandPoisson.CrossoverArcSpatialOrdinaryFactorization
public import NHBandPoisson.GinibreRedistributedPolarIntegral

/-! Gaussian polar redistribution applies to the full determinant
with an independent ordinary source at every site. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator NNReal ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {L k m : ℕ}
local notation "J" => Fin L
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (Fin m) (Fin m) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => J × (F × F) → ℂ
local notation "V" => GinibrePolarVariable L k

def ginibreFormalSpatialFactoredDeterminant {C : Type*} [CommRing C] (φ : ℂ→+*C)
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ)
    (n : ℕ) (x y : J→Matrix F F C) : C :=
  (ginibreFormalSpecialMatrix φ D z E B x y).det *
    ∏ i : J,(ginibreFormalOrdinaryMatrix φ (a i) (fun j ↦ w j i) i x y).det^n

def ginibreSpatialFactoredDeterminantPolynomial
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ) (n : ℕ) : MvPolynomial V ℂ :=
  ginibreFormalSpatialFactoredDeterminant MvPolynomial.C D z a E B w n
    (fun i ↦ Matrix.of (fun p q ↦ MvPolynomial.X (true,(i,(p,q)))))
    (fun i ↦ Matrix.of (fun p q ↦ MvPolynomial.X (false,(i,(p,q)))))

theorem eval_ginibreSpatialFactoredDeterminantPolynomial
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ) (n : ℕ) (x y : J→M) :
    MvPolynomial.eval (ginibrePolarPolynomialValues x y)
      (ginibreSpatialFactoredDeterminantPolynomial D z a E B w n)=
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n x y := by
  let v := ginibrePolarPolynomialValues x y
  let x₀ (i : J) : Matrix F F (MvPolynomial V ℂ) := Matrix.of (fun p q ↦ MvPolynomial.X (true,(i,(p,q))))
  let y₀ (i : J) : Matrix F F (MvPolynomial V ℂ) := Matrix.of (fun p q ↦ MvPolynomial.X (false,(i,(p,q))))
  have hS : (ginibreFormalSpecialMatrix MvPolynomial.C D z E B x₀ y₀).map (MvPolynomial.eval v)=
      ginibreFormalSpecialMatrix (RingHom.id ℂ) D z E B x y := by
    ext (p|p) (q|q) <;>
      simp [ginibreFormalSpecialMatrix,Matrix.of_apply,x₀,y₀,v,ginibrePolarPolynomialValues]
  have hO (i : J) : (ginibreFormalOrdinaryMatrix MvPolynomial.C (a i) (fun j ↦ w j i) i x₀ y₀).map
      (MvPolynomial.eval v)=ginibreFormalOrdinaryMatrix (RingHom.id ℂ) (a i) (fun j ↦ w j i) i x y := by
    ext (p|p) (q|q) <;>
      simp [ginibreFormalOrdinaryMatrix,Matrix.of_apply,x₀,y₀,v,ginibrePolarPolynomialValues]
    all_goals by_cases h : p=q <;> simp [Matrix.diagonal_apply,h]
  change (MvPolynomial.eval v) (ginibreFormalSpatialFactoredDeterminant MvPolynomial.C D z a E B w n x₀ y₀)=_
  simp only [ginibreFormalSpatialFactoredDeterminant,map_mul,map_prod,map_pow,RingHom.map_det,
    RingHom.mapMatrix_apply,hS,hO]

theorem ginibreFormalSpatialFactoredDeterminant_fromDiagonalArguments
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ) (n : ℕ) (g : X) :
    ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
      (fun i ↦ Matrix.of (fun p q ↦ g (i,(p,q))))
      (fun i ↦ Matrix.of (fun p q ↦ conj (g (i,(q,p)))))=
      (ginibreDualityFlavorCovarianceMatrix D z E B g).det*
        ∏ i : J,(ginibreOrdinaryCoordinateMatrix (a i) (fun j ↦ w j i) i g).det^n := rfl

theorem integral_ginibreFormalSpatialFactoredDeterminant_redistribution
    (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A) (w : J→J→ℂ)
    (T : J→M) (hT : ∀ i,(T i).PosDef) (n : ℕ) :
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ unit : J→ComplexUnitary F,
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
        (fun i ↦ T i*(unit i).val) (fun i ↦ (unit i).valᴴ*T i) ∂μ)=
    ∫ unit : J→ComplexUnitary F,
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
        (fun i ↦ T i*T i*(unit i).val) (fun i ↦ (unit i).valᴴ) ∂μ := by
  have h := integral_ginibrePolarPolynomial_redistribution T hT
    (ginibreSpatialFactoredDeterminantPolynomial D z a E B w n)
  simpa only [eval_ginibreSpatialFactoredDeterminantPolynomial] using h

set_option maxHeartbeats 3400000 in
theorem integral_ginibreSpatialFactoredGaussian_eq_redistributed
    (width : ℝ≥0) (hWidth : 0<width) (D : A) (z : F→ℂ) (a : J→F→ℂ) (E B : J→A)
    (w : J→J→ℂ) (n : ℕ) :
    let σ : ℝ≥0 := (2*width)⁻¹
    let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw width k k)
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ g : X,(ginibreDualityFlavorCovarianceMatrix D z E B g).det*
      ∏ i : J,(ginibreOrdinaryCoordinateMatrix (a i) (fun j ↦ w j i) i g).det^n
      ∂Measure.pi (fun _ ↦ circularGaussian σ))=
    ∫ R : J→M,∫ Y : J→U,
      ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
        (fun i ↦ R i*(Y i).val) (fun i ↦ (Y i).valᴴ) ∂μ ∂ν := by
  intro σ ν μ
  let K (g : X) := ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
    (fun i ↦ Matrix.of (fun p q ↦ g (i,(p,q))))
    (fun i ↦ Matrix.of (fun p q ↦ conj (g (i,(q,p)))))
  let ρ := Measure.pi (fun _ : J × (F × F) ↦ circularGaussian σ)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw width k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul (width:ℝ)⁻¹).measurable.aemeasurable)).mpr inferInstance
  let pack (p : (J→M) × (J→U)) (i : J) := (p.1 i,p.2 i)
  let T (p : (J→M) × (J→U)) := ginibrePolarFlatArray (pack p)
  have hT : MeasurePreserving T (ν.prod μ) ρ :=
    (measurePreserving_ginibrePolarFlatArray width hWidth).comp
      (measurePreserving_pi_prod_assemble (fun _ : J ↦ ginibreScaledWishartLaw width k k)
        (fun _ : J ↦ complexUnitaryHaar F))
  let e : (J × (F × F))≃(J × (F × F)) := (Equiv.refl J).prodCongr (Equiv.prodComm F F)
  have hK : Integrable K ρ := by
    have h := integrable_circularGaussianMixedPolynomial (fun _ ↦ σ) e
      (ginibreSpatialFactoredDeterminantPolynomial D z a E B w n)
    apply h.congr
    refine Filter.Eventually.of_forall fun x ↦ ?_
    let x₁ (i : J) : M := Matrix.of (fun p q ↦ x (i,(p,q)))
    let x₂ (i : J) : M := Matrix.of (fun p q ↦ conj (x (i,(q,p))))
    have hEq : circularGaussianMixedCoordinates e x=ginibrePolarPolynomialValues x₁ x₂ := by
      funext p
      rcases p with ⟨b,i,p,q⟩
      cases b <;> rfl
    change (MvPolynomial.eval (circularGaussianMixedCoordinates e x))
      (ginibreSpatialFactoredDeterminantPolynomial D z a E B w n)=K x
    rw [hEq]
    exact eval_ginibreSpatialFactoredDeterminantPolynomial D z a E B w n x₁ x₂
  have hMap : (∫ g,K g ∂ρ)=∫ p,K (T p) ∂ν.prod μ := by
    have hMeas : AEStronglyMeasurable K ((ν.prod μ).map T) := hT.map_eq ▸ hK.aestronglyMeasurable
    rw [← hT.map_eq,integral_map hT.measurable.aemeasurable hMeas]
  have hArgs (p : (J→M) × (J→U)) :
      K (T p)=ginibreFormalSpatialFactoredDeterminant (RingHom.id ℂ) D z a E B w n
        (fun i ↦ CFC.sqrt (p.1 i)*(p.2 i).val)
        (fun i ↦ (p.2 i).valᴴ*CFC.sqrt (p.1 i)) := by
    have hUpper (i : J) :
      (Matrix.of (fun p' q ↦ T p (i,(p',q))))=CFC.sqrt (p.1 i)*(p.2 i).val := rfl
    have hLower (i : J) :
      (Matrix.of (fun p' q ↦ conj (T p (i,(q,p')))))=(p.2 i).valᴴ*CFC.sqrt (p.1 i) := by
      change (CFC.sqrt (p.1 i)*(p.2 i).val)ᴴ=_
      have hh : (CFC.sqrt (p.1 i))ᴴ=CFC.sqrt (p.1 i) :=
        (CFC.sqrt_nonneg (p.1 i)).isSelfAdjoint
      rw [Matrix.conjTranspose_mul,hh]
    simp only [K,hUpper,hLower]
  have hFull : ∀ᵐ R ∂ν,∀ i : J,(R i).PosDef := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ:=fun _ : J ↦ ginibreScaledWishartLaw width k k) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_posDef width hWidth)
  simp_rw [← ginibreFormalSpatialFactoredDeterminant_fromDiagonalArguments D z a E B w n]
  change (∫ g,K g ∂ρ)=_
  have hInt : Integrable (fun p ↦ K (T p)) (ν.prod μ) := hT.integrable_comp_of_integrable hK
  rw [hMap,integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [hFull] with R hR
  simp_rw [hArgs]
  have hSq (i : J) : CFC.sqrt (R i)*CFC.sqrt (R i)=R i :=
    CFC.sqrt_mul_sqrt_self _ (hR i).posSemidef.nonneg
  have hPos (i : J) : (CFC.sqrt (R i)).PosDef := by
    have hUnit := (Matrix.isUnit_iff_isUnit_det (R i)).mp (hR i).isUnit
    rw [← hSq i,Matrix.det_mul] at hUnit
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (R i))).posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hUnit))
  simpa only [hSq] using integral_ginibreFormalSpatialFactoredDeterminant_redistribution D z a E B w _ hPos n

end NHBandPoisson
