module

public import NHBandPoisson.CrossoverRankOneHaarBlockLaw
public import NHBandPoisson.PeriodicEigenlineBlockMass

/-! The rank-one flag block mass is invariant under basis changes
and equals the actual right eigenline block mass on every simple fibre. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "V" => Matrix R (Fin 1) ℂ
local notation "E" => SchurFlagChartCoordinates 1 m
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)

def crossoverRankOneSchurSiteVector (d : R ≃ I) (X : V) : BandVector (1+k) (l+1) :=
  fun p ↦ X (d.symm p) 0

def crossoverRankOneSchurColumnMark (d : R ≃ I) (X : V) : J → ℝ :=
  normalizeCoordinateWeights (blockMass (crossoverRankOneSchurSiteVector d X))

theorem continuous_crossoverRankOneSchurSiteVector (d : R ≃ I) :
    Continuous (crossoverRankOneSchurSiteVector d) :=
  continuous_pi fun p ↦ (continuous_apply 0).comp (continuous_apply (d.symm p))

theorem measurable_crossoverRankOneSchurColumnMark (d : R ≃ I) :
    Measurable (crossoverRankOneSchurColumnMark d) :=
  (measurable_normalizeCoordinateWeights _).comp (measurable_pi_iff.mpr fun i ↦
    (continuous_blockMass i).measurable.comp (continuous_crossoverRankOneSchurSiteVector d).measurable)

theorem crossoverRankOneSchurColumnMark_mul (d : R ≃ I) (X : V) (C : Matrix (Fin 1) (Fin 1) ℂ)
    (hC : C.det ≠ 0) : crossoverRankOneSchurColumnMark d (X*C)=crossoverRankOneSchurColumnMark d X := by
  have hV : crossoverRankOneSchurSiteVector d (X*C)=C 0 0 • crossoverRankOneSchurSiteVector d X := by
    funext p
    simp [crossoverRankOneSchurSiteVector,Matrix.mul_apply,mul_comm]
  have hMass : blockMass (C 0 0 • crossoverRankOneSchurSiteVector d X) =
      ‖C 0 0‖^2 • blockMass (crossoverRankOneSchurSiteVector d X) := by
    funext i
    exact blockMass_smul _ _ _
  rw [Matrix.det_fin_one] at hC
  unfold crossoverRankOneSchurColumnMark
  rw [hV,hMass,normalizeCoordinateWeights_smul _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hC))]

theorem crossoverRankOneSchurBlockMass_eq_blockMass (d : R ≃ I) (u : ComplexUnitary R) :
    crossoverRankOneSchurBlockMass d u = blockMass (crossoverRankOneSchurSiteVector d (schurFlagUnitaryColumns u)) := by
  funext i
  unfold crossoverRankOneSchurBlockMass
  rw [schurFlagRingBlockMass_eq_gram]
  simp only [complexWishartColumnGram,Matrix.transpose_transpose,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  change (∑ j : Fin (1+k), conj (schurFlagUnitaryColumns u (d.symm (i,j)) 0) *
      schurFlagUnitaryColumns u (d.symm (i,j)) 0).re = _
  change Complex.reCLM _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (conj (schurFlagUnitaryColumns u (d.symm (i,j)) 0) *
      schurFlagUnitaryColumns u (d.symm (i,j)) 0).re = ‖schurFlagUnitaryColumns u (d.symm (i,j)) 0‖^2
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem crossoverRankOneSchurColumnMark_unitary (d : R ≃ I) (u : ComplexUnitary R) :
    crossoverRankOneSchurColumnMark d (schurFlagUnitaryColumns u)=crossoverRankOneSchurBlockMass d u := by
  unfold crossoverRankOneSchurColumnMark
  rw [← crossoverRankOneSchurBlockMass_eq_blockMass]
  funext i
  unfold normalizeCoordinateWeights
  rw [sum_crossoverRankOneSchurBlockMass,div_one]

private theorem crossoverRankOneSchurSiteVector_ne_zero (d : R ≃ I) (x : E) :
    crossoverRankOneSchurSiteVector d (schurFlagLocalFrame x) ≠ 0 := by
  intro h
  have hz := congrFun h (d (Sum.inl 0))
  change schurFlagLocalFrame x (d.symm (d (Sum.inl 0))) 0=0 at hz
  rw [d.symm_apply_apply] at hz
  change schurFlagLocalTop x 0 0=0 at hz
  rw [schurFlagLocalTop_diag] at hz
  exact one_ne_zero hz

theorem crossoverRankOneSchurSiteVector_rightEigenpair (d : R ≃ I) (A : M)
    (x : SchurFlagInvariantPoints (A.submatrix d d)) :
    RightEigenpair A (schurFlagChartEigenvalues x.val 0)
      (crossoverRankOneSchurSiteVector d (schurFlagLocalFrame x.val)) := by
  let T := schurFlagLocalFrame x.val
  let B := schurFlagUpperDirection 1 m x.val
  funext p
  have h := congrArg (fun F : V ↦ F (d.symm p) 0) x.property
  change ((A.submatrix d d)*T) (d.symm p) 0=(T*B) (d.symm p) 0 at h
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,d.apply_symm_apply,Fin.sum_univ_one] at h
  let f (q : I) := A p q * crossoverRankOneSchurSiteVector d T q
  have hSum : (∑ q : R,A p (d q)*T q 0)=∑ q : I,f q := by
    simpa only [f,crossoverRankOneSchurSiteVector,d.symm_apply_apply] using d.sum_comp f
  rw [hSum] at h
  change (∑ q : I, f q)=B 0 0*T (d.symm p) 0
  rwa [mul_comm]

theorem crossoverRankOneSchurColumnMark_eq_rightEigenline (d : R ≃ I) (A : M)
    (hA : A.charpoly.Separable) (j : BandEigenvalueIndex (1+k) (l+1))
    (x : SchurFlagInvariantPoints (A.submatrix d d))
    (hz : schurFlagChartEigenvalues x.val 0=orderedEigenvalues A j) :
    crossoverRankOneSchurColumnMark d (schurFlagLocalFrame x.val) =
      markedBlockMass (orderedRightLine A j) := by
  let v := crossoverRankOneSchurSiteVector d (schurFlagLocalFrame x.val)
  have hV := crossoverRankOneSchurSiteVector_rightEigenpair d A x
  rw [hz] at hV
  obtain ⟨w,hw,hwe,hP⟩ := orderedRightLine_spec hA j
  obtain ⟨c,hc⟩ := rightEigenpair_eq_smul_of_separable hA
    (crossoverRankOneSchurSiteVector_ne_zero d x.val) hV hwe
  have hsn : ‖c‖^2 ≠ 0 := by
    intro hs
    rw [← hc,totalMass_smul,hs,zero_mul] at hw
    exact zero_ne_one hw
  have hM : blockMass w=‖c‖^2 • blockMass v := by
    rw [← hc]
    funext i
    exact blockMass_smul c v i
  unfold crossoverRankOneSchurColumnMark
  rw [hP,← normalizeCoordinateWeights_smul _ hsn,← hM]
  funext i
  rw [markedBlockMass_lineProjector]
  change blockMass w i / totalMass w = _
  rw [hw,div_one]

end NHBandPoisson
