module

public import NHBandPoisson.CrossoverBulkNormalizedReference
public import NHBandPoisson.CrossoverBulkAngularDecodedMean

/-! Rotating the radial field along with the angular anchor preserves
the retained bulk scalar determinant and its cutoff. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "I" => J×(F×F)
local notation "A" => Matrix I I ℂ
local notation "V" => J×(Fin (k+1)×Fin (k+1))→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem ginibreRingAngularLower_left_mul (v : U) (y : J→U) (i : J) :
    ginibreRingAngularLower (fun j ↦ v*y j) i=ginibreRingAngularLower y i*v.valᴴ := by
  unfold ginibreRingAngularLower
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change ginibreRingOrdinaryWeight j i • (v.val*(y j).val)ᴴ=
    (ginibreRingOrdinaryWeight j i • (y j).valᴴ)*v.valᴴ
  rw [Matrix.conjTranspose_mul,Matrix.smul_mul]

theorem ginibreRingRadialShift_scalar_left_mul (v : U) (y : J→U) (a : ℂ) (i : J) :
    ginibreRingRadialShift (fun _ ↦ a) (fun j ↦ v*y j) i=
      v.val*ginibreRingRadialShift (fun _ ↦ a) y i*v.valᴴ := by
  have hDiag : Matrix.diagonal (fun _ : F ↦ a)=a • (1:M) := by
    ext j t
    by_cases h : j=t <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  have hInv : (v.valᴴ)⁻¹=v.val := Matrix.inv_eq_right_inv (complexUnitary_conjTranspose_mul v)
  unfold ginibreRingRadialShift
  rw [ginibreRingAngularLower_left_mul,Matrix.mul_inv_rev,hInv,hDiag]
  change _*(v.val*(y i).val)ᴴ=_
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]

set_option maxHeartbeats 5200000 in
theorem det_ginibreRingGaugedAugmented_left_mul (v : U) (g h R : J→M) (y : J→U) (a : ℂ) :
    (ginibreRingGaugedAugmented g h (fun i ↦ v.val*R i*v.valᴴ) (fun i ↦ v*y i) a).det =
      (ginibreRingGaugedAugmented g h R y a).det := by
  let T := ginibreRingFlavorDiagonal (fun _ : J ↦ v.val)
  let Θ := ginibreRingThetaMatrix g h
  let B := ginibreRingFlavorDiagonal (fun i ↦ R i*(y i).val)
  let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h y)
  have hV : v.valᴴ*v.val=1 := complexUnitary_conjTranspose_mul v
  have hV' : v.val*v.valᴴ=1 := complexUnitary_mul_conjTranspose v
  have hU : T*Tᴴ=1 := by
    unfold T
    rw [ginibreRingFlavorDiagonal_conjTranspose,ginibreRingFlavorDiagonal_mul]
    simp only [hV',ginibreRingFlavorDiagonal_one]
  have hB : ginibreRingFlavorDiagonal (fun i ↦ (v.val*R i*v.valᴴ)*(v*y i).val)=T*B := by
    unfold T B
    rw [ginibreRingFlavorDiagonal_mul]
    congr 1
    funext i
    change (v.val*R i*v.valᴴ)*(v.val*(y i).val)=v.val*(R i*(y i).val)
    rw [Matrix.mul_assoc (v.val*R i),← Matrix.mul_assoc v.valᴴ,hV,Matrix.one_mul,Matrix.mul_assoc]
  have hΘ : T*Θ*Tᴴ=Θ := by
    unfold T Θ ginibreRingThetaMatrix
    rw [ginibreRingFlavorDiagonal_conjTranspose,ginibreRingFlavorDiagonal_mul_blocks,
      ginibreRingFlavorBlocks_mul_diagonal]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hV']
  have hK : ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h (fun i ↦ v*y i))=K*Tᴴ := by
    unfold K T
    rw [ginibreRingFlavorDiagonal_conjTranspose,ginibreRingFlavorBlocks_mul_diagonal]
    congr 1
    funext i j
    have hMul (p : J) : (v*y p).val=v.val*(y p).val := rfl
    unfold ginibreRingEdgeBlocks
    simp only [Matrix.add_mul,ite_mul,Matrix.zero_mul,Matrix.smul_mul,hMul,
      Matrix.conjTranspose_mul]
  rw [det_ginibreRingGaugedAugmented_eq_ungauged,det_ginibreRingGaugedAugmented_eq_ungauged]
  change (ginibreScalarAugmentedOperator _ Θ _ a).det=(ginibreScalarAugmentedOperator B Θ K a).det
  rw [hB,hK]
  have hConj : ginibreScalarAugmentedOperator (T*B) Θ (K*Tᴴ) a=
      Matrix.fromBlocks T 0 0 (1:A)*ginibreScalarAugmentedOperator B Θ K a*
        Matrix.fromBlocks (1:A) 0 0 Tᴴ := by
    simp only [ginibreScalarAugmentedOperator,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,
      Matrix.mul_zero,add_zero,zero_add,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,smul_zero,hΘ]
  rw [hConj,Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,mul_one,one_mul,mul_right_comm,← Matrix.det_mul,hU,Matrix.det_one,one_mul]

theorem crossoverBulkScalarAngularPhase_anchor_eq (v v' : ComplexUnitary (Fin (k+1))) (Z : V) :
    crossoverBulkScalarAngularPhase v Z=crossoverBulkScalarAngularPhase v' Z := by
  simp only [crossoverBulkScalarAngularPhase,trace_crossoverCenterPhysicalAngularLog]

theorem crossoverBulkRetainedNormalizedChart_anchor_eq {Ω : Type*}
    (v v' : Ω→ComplexUnitary (Fin (k+1))) (Z : Ω→V) (b : ℝ) :
    crossoverBulkRetainedNormalizedChart v Z b=crossoverBulkRetainedNormalizedChart v' Z b := by
  ext z
  unfold crossoverBulkRetainedNormalizedChart crossoverBulkPhysicalChartSize
  simp only [norm_crossoverCenterPhysicalAngularLog_eq]

def crossoverBulkConjugateRadial {k : ℕ} (v : ComplexUnitary (Fin k))
    (S : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ := v.val*S*v.valᴴ

theorem continuous_crossoverBulkConjugateRadial {k : ℕ} (v : ComplexUnitary (Fin k)) :
    Continuous (crossoverBulkConjugateRadial v) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem crossoverBulkShiftedScalarFirstTrace_conj (v : ComplexUnitary (Fin (k+1)))
    (a : ℂ) (S : J→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    crossoverBulkShiftedScalarFirstTrace a (crossoverBulkConjugateRadial v ∘ S)=
      crossoverBulkShiftedScalarFirstTrace a S := by
  unfold crossoverBulkShiftedScalarFirstTrace
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (v.val*S i*v.valᴴ-1).trace=(S i-1).trace
  rw [Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm (v.val*S i) v.valᴴ,
    ← Matrix.mul_assoc,complexUnitary_conjTranspose_mul,Matrix.one_mul]

theorem crossoverBulkNormalizedScalarFactor_anchor_conj
    (a : ℂ) (x : J→X) (v v' : ComplexUnitary (Fin (k+1))) (Z : V)
    (S : J→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) :
    crossoverBulkNormalizedScalarFactor a x (v*v') Z (crossoverBulkConjugateRadial v ∘ S)=
      crossoverBulkNormalizedScalarFactor a x v' Z S := by
  let y := ginibreClosedHeightReadout v' (crossoverCompactDecodedChartIncrements Z)
  have hY : ginibreClosedHeightReadout (v*v') (crossoverCompactDecodedChartIncrements Z)=
      fun i ↦ v*y i := by
    funext i
    unfold y ginibreClosedHeightReadout
    rw [mul_assoc]
  unfold crossoverBulkNormalizedScalarFactor
  rw [hY,crossoverBulkShiftedScalarFirstTrace_conj,crossoverBulkScalarAngularPhase_anchor_eq (v*v') v' Z]
  have hR : (fun i ↦ (crossoverBulkConjugateRadial v ∘ S) i-
      ginibreRingRadialShift (fun _ ↦ a) (fun j ↦ v*y j) i)=
      fun i ↦ v.val*(S i-ginibreRingRadialShift (fun _ ↦ a) y i)*v.valᴴ := by
    funext i
    rw [ginibreRingRadialShift_scalar_left_mul]
    simp only [Function.comp_apply,crossoverBulkConjugateRadial,Matrix.mul_sub,Matrix.sub_mul]
  dsimp only
  rw [hR,det_ginibreRingGaugedAugmented_left_mul]

theorem norm_crossoverBulkConjugateRadial_sub_one (v : U) (S : M) :
    ‖crossoverBulkConjugateRadial v S-1‖=‖S-1‖ := by
  have h : crossoverBulkConjugateRadial v S-1=v.val*(S-1)*v.valᴴ := by
    unfold crossoverBulkConjugateRadial
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,complexUnitary_mul_conjTranspose]
  rw [h,← show (v⁻¹).val=v.valᴴ from rfl,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem mem_crossoverBulkRetainedNormalizedChart_anchor_conj {Ω : Type*}
    (v : ComplexUnitary (Fin (k+1))) (anchor : Ω→ComplexUnitary (Fin (k+1))) (Z : Ω→V)
    (b : ℝ) (S : J→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (u : Ω) (x : Fin l→X) :
    (crossoverBulkConjugateRadial v ∘ S,(u,x)) ∈
      crossoverBulkRetainedNormalizedChart (fun y ↦ v*anchor y) Z b ↔
    (S,(u,x)) ∈ crossoverBulkRetainedNormalizedChart anchor Z b := by
  rw [crossoverBulkRetainedNormalizedChart_anchor_eq _ anchor]
  unfold crossoverBulkRetainedNormalizedChart crossoverBulkPhysicalChartSize
  simp only [Set.mem_ofPred_eq,Function.comp_apply,norm_crossoverBulkConjugateRadial_sub_one]

end NHBandPoisson
