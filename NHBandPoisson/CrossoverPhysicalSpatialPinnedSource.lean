module

public import NHBandPoisson.CrossoverPhysicalPinnedSourceEntry
public import NHBandPoisson.CrossoverArcResidualDeterminant
public import NHBandPoisson.CrossoverArcSpatialMeanBlocks

/-! The physical regression with a blockwise scalar potential gives
the spatial pinned source after the same Volterra transfer. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix (J×F) F ℂ
local notation "N" => J×P

theorem crossoverPinnedSourceEntry_smul {S : Type*} [Fintype S] [LinearOrder S]
    (p : S→S→ℂ) (F₀ : S→M) (D B : M) (a : S→ℂ) (t : ℂ) (i e : S) :
    crossoverPinnedSourceEntry p F₀ (t • D) (t • B) (fun j ↦ t*a j) i e =
      t • crossoverPinnedSourceEntry p F₀ D B a i e := by
  have hShift (D : M) : t • D-(t*a i) • 1=t • (D-a i • 1) := by
    rw [smul_sub,smul_smul]
  unfold crossoverPinnedSourceEntry
  dsimp only
  simp only [hShift]
  conv_rhs => rw [smul_sub,Finset.smul_sum]
  simp only [Matrix.smul_mul,Matrix.kronecker_smul,Matrix.smul_kronecker,smul_ite,smul_zero,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (p i j) t]

/-- The scalar potential changes the two spectral sources by the same
amount on each row block of the regression residual. -/
def ginibreRingSpatialResidualBySite (Q : V) (B D : M) (a : J→ℂ) (ε : ℝ) :
    Matrix N N ℂ :=
  fun i j ↦ ginibreRingResidualBySite Q
    ((ε:ℂ) • (B-a i.1 • 1)) (D-a i.1 • 1) ε i j

@[simp] theorem ginibreRingSpatialResidualBySite_zero (Q : V) (B D : M) (ε : ℝ) :
    ginibreRingSpatialResidualBySite Q B D 0 ε=
      ginibreRingResidualBySite Q ((ε:ℂ) • B) D ε := by
  ext i j
  simp [ginibreRingSpatialResidualBySite]

theorem ginibreRingSpatialProjectedMean_apply (Q : V) (T : J→M)
    (i j : J×F) :
    ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q 1 1 T 0 i j =
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (T i.1) i j := by
  simp only [ginibreSpatialProjectedFlagMean,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    sub_zero,ginibreAmbientFlagMean,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : i.1=s
  · rw [h]
  · simp only [ginibreRingAmplitudeBlock,Matrix.mul_assoc,Matrix.diagonal_mul,h,ite_false,zero_mul]

theorem ginibreRingSpatialResidualBySite_eq_projectedMean
    (Q : V) (B D : M) (a : J→ℂ) (ε : ℝ) :
    let T (i : J) := (ε:ℂ) • (B-a i • 1)
    let M₀ := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q 1 1 T 0
    let E := (Equiv.prodAssoc J F F).symm
    ginibreRingSpatialResidualBySite Q B D a ε =
      (Matrix.of (fun i j : N ↦ if i.1=j.1 then
        ((1:M) ⊗ₖ ((ε:ℂ) • (D-a i.1 • 1))) i.2 j.2 else 0))-
        (M₀ ⊗ₖ (1:M)).submatrix E E := by
  intro T M₀ E
  ext ⟨i,p⟩ ⟨j,q⟩
  have h (i j : J×F) : M₀ i j=
      ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q (T i.1) i j :=
    ginibreRingSpatialProjectedMean_apply Q T i j
  simp only [ginibreRingSpatialResidualBySite,ginibreRingResidualBySite,ginibreRingResidualBlock,
    Matrix.submatrix_apply,Equiv.prodAssoc_symm_apply,Matrix.sub_apply,Matrix.kroneckerMap_apply,Matrix.of_apply,h,T,E]
  congr 1
  by_cases he : i=j
  · subst j
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    simp [Matrix.one_apply]
  · rw [Matrix.one_apply_ne (fun hp ↦ he (congrArg Prod.fst hp)),zero_mul,ite_eq_right he]

theorem ginibreRingSpatialResidualBySite_mul_causalAmplitude
    (Q : V) (B D : M) (a : J→ℂ) (ε : ℝ)
    (hC : ∀ i : J,(flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef) :
    ginibreRingSpatialResidualBySite Q B D a ε*ginibreRingCausalAmplitude Q =
      ginibreRingCausalAmplitude Q*((ε:ℂ) • crossoverTensorSource D B) := by
  ext i j
  let V₀ := ginibreRingCausalAmplitude Q
  let X := ginibreRingResidualBySite Q ((ε:ℂ) • (B-a i.1 • 1)) (D-a i.1 • 1) ε
  have hEntry : (ginibreRingSpatialResidualBySite Q B D a ε*V₀) i j=(X*V₀) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hX := ginibreRingResidualBySite_mul_causalAmplitude Q
    ((ε:ℂ) • (B-a i.1 • 1)) (D-a i.1 • 1) ε hC
  have hB : (1:M) ⊗ₖ ((ε:ℂ) • (D-a i.1 • 1))-((ε:ℂ) • (B-a i.1 • 1)) ⊗ₖ (1:M) =
      (ε:ℂ) • crossoverTensorSource D B := by
    rw [Matrix.kronecker_smul,Matrix.smul_kronecker,← smul_sub]
    change (ε:ℂ) • crossoverTensorSource (D-a i.1 • 1) (B-a i.1 • 1)=_
    simp only [sub_eq_add_neg,← neg_smul,crossoverTensorSource_translate]
  change (ginibreRingSpatialResidualBySite Q B D a ε*V₀) i j=_
  rw [hEntry,show X*V₀=_ from hX,hB]

set_option maxHeartbeats 1700000 in
theorem ginibreRingCausalSpatialBlock_physical_spatial_source
    (Q : V) (B D : M) (a : J→ℂ) (ε : ℝ) (i j : J) :
    let A (s : J) := ginibreRingBlockRows Q s ⊗ₖ (1:M)
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    ginibreRingCausalSpatialBlock
      (ginibreRingSpatialResidualBySite Q B D a ε*ginibreRingCutAmplitudeTransfer Q) i j =
      (ε:ℂ) • (A i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D B a i j*(A j)⁻¹) := by
  intro A G
  let T := (ε:ℂ) • (B-a i • (1:M))
  let D' := D-a i • (1:M)
  have hRows : ginibreRingCausalSpatialBlock
      (ginibreRingSpatialResidualBySite Q B D a ε*ginibreRingCutAmplitudeTransfer Q) i j =
      ginibreRingCausalSpatialBlock
        (ginibreRingResidualBySite Q T D' ε*ginibreRingCutAmplitudeTransfer Q) i j := by
    ext p q
    simp only [ginibreRingCausalSpatialBlock,Matrix.submatrix_apply,Matrix.mul_apply]
    rfl
  have hSource : crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G ((ε:ℂ) • D') T 0 i j =
      (ε:ℂ) • crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D B a i j := by
    calc
      _ = (ε:ℂ) • crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D' (B-a i • 1) 0 i j := by
        simpa only [Pi.zero_apply,mul_zero,← Pi.zero_def,T] using
          (crossoverPinnedSourceEntry_smul ginibreRingOrdinaryWeight G D' (B-a i • 1) 0 (ε:ℂ) i j)
      _ = _ := by simp only [crossoverPinnedSourceEntry,Pi.zero_apply,zero_smul,sub_zero,D']
  rw [hRows,ginibreRingCausalSpatialBlock_physical_pinned_source,hSource,Matrix.mul_smul,Matrix.smul_mul]

theorem ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource
    (Q : V) (B D : M) (a : J→ℂ) (ε : ℝ) :
    let A (s : J) := ginibreRingBlockRows Q s ⊗ₖ (1:M)
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    ginibreRingSpatialResidualBySite Q B D a ε*ginibreRingCutAmplitudeTransfer Q =
      crossoverArcLiftedSourceResidual G D B a A (fun i ↦ (A i)⁻¹) ε := by
  intro A G
  ext i j
  exact congrArg (fun a : Matrix P P ℂ ↦ a i.2 j.2)
    (ginibreRingCausalSpatialBlock_physical_spatial_source Q B D a ε i.1 j.1)

end NHBandPoisson
