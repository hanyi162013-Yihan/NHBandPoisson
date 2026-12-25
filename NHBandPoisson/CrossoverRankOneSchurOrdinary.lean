module

public import NHBandPoisson.CrossoverRankOneChartFrames
public import NHBandPoisson.CrossoverExponentialRadialScale
public import NHBandPoisson.GammaTiltedLogMoments
public import NHBandPoisson.GinibreWishartTraceMoments
public import NHBandPoisson.GinibreWishartMatrixConcentration
public import NHBandPoisson.SchurFlagRingRedistributedFactors

/-! At rank one the redistributed ordinary determinant is the
scalar polynomial in the exponential radial variable and two angular increments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace NHBandPoisson

local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

theorem ginibreScaledWishartLaw_rankOne_eq_expMap {w : ℝ} (hw : 0<w) :
    ginibreScaledWishartLaw w 1 1 =
      (expMeasure w).map (fun r : ℝ ↦ crossoverRankOneScalarMatrix (r:ℂ)) := by
  let μ := ginibreScaledWishartLaw w 1 1
  let T (R : M) := w*R.trace.re
  let S (x : ℝ) := crossoverRankOneScalarMatrix ((x/w:ℝ):ℂ)
  let f (x : ℝ) := crossoverRankOneScalarMatrix (x:ℂ)
  have hf : Measurable f := ((Complex.continuous_ofReal).smul (continuous_const (y := (1:M)))).measurable
  have hS : Measurable S := hf.comp (measurable_id.div_const _)
  have hT : Measurable T := ((Complex.continuous_re.comp continuous_id.matrix_trace).const_mul w).measurable
  have hGamma : gammaMeasure 1 1=expMeasure 1 := by
    have hWeight : gammaNatShapeWeight 0=(1:ℝ→ℝ≥0∞) := by
      funext x
      simp [gammaNatShapeWeight]
    simpa only [Nat.cast_zero,zero_add,hWeight,withDensity_one] using gammaNatShape_eq_withDensity_unitExp 0
  have hLaw : μ.map T=expMeasure 1 := by
    rw [← hGamma]
    simpa only [Nat.cast_one,mul_one] using map_ginibreScaledWishartLaw_trace (k:=1) (r:=1)
      Nat.one_pos Nat.one_pos w hw
  have hComp : S ∘ T =ᵐ[μ] id := by
    filter_upwards [ae_ginibreScaledWishartLaw_isHermitian w 1 1] with R hR
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    have h := congrArg (fun A : M ↦ (A 0 0).im) hR
    simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_im] at h
    have hIm : (R 0 0).im=0 := by linarith
    change crossoverRankOneScalarMatrix (((w*R.trace.re/w):ℝ):ℂ) 0 0 = R 0 0
    rw [mul_div_cancel_left₀ _ hw.ne']
    apply Complex.ext
    · simp [crossoverRankOneScalarMatrix,Matrix.trace]
    · simp [crossoverRankOneScalarMatrix,hIm]
  have hScale := (measurePreserving_crossoverUnitExpScale hw).map_eq
  calc
    μ = μ.map (S ∘ T) := by rw [Measure.map_congr hComp,Measure.map_id]
    _ = (expMeasure 1).map S := by rw [← Measure.map_map hS hT,hLaw]
    _ = _ := by
      have hD : Measurable (fun x : ℝ ↦ x/w) := measurable_id.div_const _
      change (expMeasure 1).map S=(expMeasure w).map f
      rw [← hScale,Measure.map_map hf hD]
      rfl

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => Fin 1
local notation "Prev" => Equiv.symm (finRotate (l+1))

private theorem mul_comm_rankOneMatrix (A B : M) : A*B=B*A := by
  ext i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  simp only [Matrix.mul_apply,Fin.sum_univ_one,mul_comm]

theorem ginibreRingRadialAngularFactor_crossoverRankOne (hL : 3≤l+1)
    (y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) (i : J) :
    ginibreRingRadialAngularFactor (crossoverRankOneAngularFrame y) i =
      crossoverRankOneScalarMatrix (crossoverRankOneAngularFactor (y (Prev i)) (y i)) := by
  let Y := crossoverRankOneAngularFrame y
  have hP : (Y (Prev i)).valᴴ*(Y i).val =
      crossoverRankOneScalarMatrix (Complex.exp ((y (Prev i):ℂ)*Complex.I)) := by
    have h := congrArg Matrix.conjTranspose (ginibreRingRelativeUnitary_crossoverRankOneAngularFrame y m hy (Prev i))
    rw [Equiv.apply_symm_apply] at h
    unfold ginibreRingRelativeUnitary at h
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
    rw [mul_comm_rankOneMatrix]
    rw [h]
    simp only [crossoverRankOneScalarMatrix,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Complex.star_def,
      ← Complex.exp_conj, map_mul, map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,mul_comm Complex.I]
  have hN : (Y (finRotate (l+1) i)).valᴴ*(Y i).val =
      crossoverRankOneScalarMatrix (Complex.exp (-(y i:ℂ)*Complex.I)) := by
    rw [mul_comm_rankOneMatrix]
    have h := ginibreRingRelativeUnitary_crossoverRankOneAngularFrame y m hy i
    change (Y i).val*(Y (finRotate (l+1) i)).valᴴ=_ at h
    rwa [show -Complex.I*(y i:ℂ)=-(y i:ℂ)*Complex.I by ring] at h
  have hI : (Y i).valᴴ*(Y i).val=1 := Unitary.star_mul_self_of_mem (Y i).property
  unfold ginibreRingRadialAngularFactor
  rw [ginibreRingAngularLower_eq_neighbors hL]
  change (1/3:ℂ) • ((Y (Prev i)).valᴴ+(Y i).valᴴ+(Y (finRotate (l+1) i)).valᴴ)*(Y i).val=_
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,hP,hI,hN]
  unfold crossoverRankOneScalarMatrix crossoverRankOneAngularFactor
  ext a b
  have ha : a=0 := Subsingleton.elim _ _
  have hb : b=0 := Subsingleton.elim _ _
  subst a
  subst b
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  ring

theorem crossoverRankOneOrdinaryRedistributedFactor_eq (hL : 3≤l+1) (a : ℂ) (r y : J → ℝ)
    (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) (i : J) :
    ginibreRingOrdinaryRedistributedFactor (fun _ : I ↦ a)
      (fun j ↦ crossoverRankOneScalarMatrix (r j:ℂ)) (crossoverRankOneAngularFrame y) i =
      ((‖a‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(r i:ℂ) := by
  let Y := crossoverRankOneAngularFrame y
  let Ψ := ginibreRingAngularLower Y i
  let D := ginibreFormalOrdinaryMatrix (RingHom.id ℂ) (fun _ : I ↦ a)
    (fun j ↦ ginibreRingOrdinaryWeight j i) i
    (fun j ↦ crossoverRankOneScalarMatrix (r j:ℂ)*(Y j).val) (fun j ↦ (Y j).valᴴ)
  let e : Fin 2 ≃ (I⊕I) := (finSumFinEquiv : I⊕I ≃ Fin (1+1)).symm
  have he₀ : e 0=Sum.inl 0 := rfl
  have he₁ : e 1=Sum.inr 0 := rfl
  change D.det=_
  rw [← Matrix.det_submatrix_equiv_self e D,Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply,he₀,he₁,D,ginibreFormalOrdinaryMatrix,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.diagonal_map,Matrix.diagonal_apply_eq,Matrix.neg_apply,RingHom.id_apply,Matrix.of_apply]
  have hΨ : (∑ j, ginibreRingOrdinaryWeight j i*((Y j).valᴴ 0 0))=Ψ 0 0 := by
    simp only [Ψ,ginibreRingAngularLower,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [hΨ]
  have hT : (Ψ* (Y i).val) 0 0=crossoverRankOneAngularFactor (y (Prev i)) (y i) := by
    rw [show Ψ*(Y i).val=ginibreRingRadialAngularFactor Y i from rfl,
      ginibreRingRadialAngularFactor_crossoverRankOne hL y m hy]
    simp [crossoverRankOneScalarMatrix]
  rw [Matrix.mul_apply,Fin.sum_univ_one] at hT
  rw [Complex.mul_conj]
  simp only [crossoverRankOneScalarMatrix,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply,
    smul_eq_mul,Complex.normSq_eq_norm_sq]
  rw [← hT]
  ring

end NHBandPoisson
