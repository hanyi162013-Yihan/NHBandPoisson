module

public import NHBandPoisson.BoxScalarDiagonalMoment
public import NHBandPoisson.OpenBlockUnitary
public import NHBandPoisson.BoxResolventTranspose

/-! Events determined by the sizes of the undirected bonds preserve
transpose and block-unitary invariance, and leave scalar diagonal
entries available for conditional averaging. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius ENNReal BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem matrixSquareMass_conjTranspose {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    matrixSquareMass Aᴴ=matrixSquareMass A := by
  rw [← frobenius_norm_sq_eq_matrixSquareMass,← frobenius_norm_sq_eq_matrixSquareMass,
    Matrix.frobenius_norm_conjTranspose]

theorem matrixSquareMass_unitary_mul {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : Uᴴ*U=1) (A : Matrix I J ℂ) :
    matrixSquareMass (U*A)=matrixSquareMass A := by
  unfold matrixSquareMass
  apply Finset.sum_congr rfl
  intro j _
  exact sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one U hU (A.col j)

theorem matrixSquareMass_mul_unitaryAdjoint {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (U : Matrix J J ℂ) (hU : Uᴴ*U=1) (A : Matrix I J ℂ) :
    matrixSquareMass (A*Uᴴ)=matrixSquareMass A := by
  have h := matrixSquareMass_unitary_mul U hU Aᴴ
  rw [← Matrix.conjTranspose_conjTranspose (A*Uᴴ),Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,matrixSquareMass_conjTranspose,h,matrixSquareMass_conjTranspose]

noncomputable def openBondSquareProfile (A : BandMatrix W (n+1)) (j : Fin n) : ℝ :=
  max (matrixSquareMass (extractBlock A j.castSucc j.succ))
    (matrixSquareMass (extractBlock A j.succ j.castSucc))

theorem measurable_openBondSquareProfile (W n : ℕ) :
    Measurable (openBondSquareProfile (W := W) (n := n)) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_matrixSquareMass.comp (measurable_extractBlock W j.castSucc j.succ)).max
    (measurable_matrixSquareMass.comp (measurable_extractBlock W j.succ j.castSucc))

theorem openBondSquareProfile_transpose (A : BandMatrix W (n+1)) :
    openBondSquareProfile Aᵀ=openBondSquareProfile A := by
  funext j
  unfold openBondSquareProfile
  have h (b c : Fin (n+1)) : extractBlock Aᵀ b c=(extractBlock A c b)ᵀ := rfl
  rw [h,h,matrixSquareMass_transpose,matrixSquareMass_transpose,max_comm]

theorem openBondSquareProfile_blockConjugation (A : BandMatrix W (n+1))
    (U : Fin (n+1) → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b*(U b)ᴴ=1) :
    openBondSquareProfile (diagonalBlockMatrix U*A*(diagonalBlockMatrix U)ᴴ)=openBondSquareProfile A := by
  have hu (b : Fin (n+1)) : (U b)ᴴ*U b=1 := mul_eq_one_comm.mp (hU b)
  have h (b c : Fin (n+1)) :
      matrixSquareMass (extractBlock (diagonalBlockMatrix U*A*(diagonalBlockMatrix U)ᴴ) b c)
        =matrixSquareMass (extractBlock A b c) := by
    rw [diagonalBlockMatrix_conjTranspose,extractBlock_mul_diagonalBlockMatrix,
      extractBlock_diagonalBlockMatrix_mul,matrixSquareMass_mul_unitaryAdjoint _ (hu c),
      matrixSquareMass_unitary_mul _ (hu b)]
  funext j
  unfold openBondSquareProfile
  rw [h,h]

theorem openBondSquareProfile_eq_of_scalarDiagExterior {A B : BandMatrix W (n+1)} {a : Site W (n+1)}
    (h : scalarDiagonalExteriorEq a A B) : openBondSquareProfile A=openBondSquareProfile B := by
  have hv (b c : Fin (n+1)) (hbc : b≠c) : extractBlock A b c=extractBlock B b c := by
    ext i j
    apply h
    by_cases hb : (b,i)=a
    · exact Or.inr (fun hc ↦ hbc (congrArg Prod.fst (hb.trans hc.symm)))
    · exact Or.inl hb
  funext j
  have hn : j.castSucc≠j.succ := by
    intro he
    have h' := congrArg (Fin.val : Fin (n+1) → ℕ) he
    simp at h'
  unfold openBondSquareProfile
  rw [hv _ _ hn,hv _ _ hn.symm]

/-- A measurable event determined by the profile of the undirected bond
sizes, including events that select the first small bond. -/
def IsOpenBondEvent (S : Set (BandMatrix W (n+1))) : Prop :=
  MeasurableSet S ∧ (∀ A B, openBondSquareProfile A=openBondSquareProfile B → (A∈S ↔ B∈S))

theorem isOpenBondEvent_preimage {S : Set (Fin n → ℝ)} (h : MeasurableSet S) :
    IsOpenBondEvent (W := W) ((openBondSquareProfile (W := W) (n := n)) ⁻¹' S) := by
  refine ⟨h.preimage (measurable_openBondSquareProfile W n),?_⟩
  intro A B hab
  change openBondSquareProfile A∈S ↔ openBondSquareProfile B∈S
  rw [hab]

theorem IsOpenBondEvent.indicator_eq_of_scalarDiagExterior {S : Set (BandMatrix W (n+1))}
    (hS : IsOpenBondEvent S) {a : Site W (n+1)} {A B : BandMatrix W (n+1)}
    (h : scalarDiagonalExteriorEq a A B) :
    S.indicator (fun _ ↦ (1:ℝ≥0∞)) A=S.indicator (fun _ ↦ (1:ℝ≥0∞)) B := by
  have he := hS.2 A B (openBondSquareProfile_eq_of_scalarDiagExterior h)
  by_cases hA : A∈S
  · rw [Set.indicator_of_mem hA,Set.indicator_of_mem (he.mp hA)]
  · rw [Set.indicator_of_notMem hA,Set.indicator_of_notMem (mt he.mpr hA)]

theorem IsOpenBondEvent.measurePreserving_restrict {S : Set (BandMatrix W (n+1))}
    (hS : IsOpenBondEvent S) (T : BandMatrix W (n+1) → BandMatrix W (n+1))
    (hT : MeasurePreserving T (openMatrixLaw W (n+1)) (openMatrixLaw W (n+1)))
    (hProfile : ∀ A, openBondSquareProfile (T A)=openBondSquareProfile A) :
    MeasurePreserving T ((openMatrixLaw W (n+1)).restrict S) ((openMatrixLaw W (n+1)).restrict S) := by
  have hPre : T ⁻¹' S=S := Set.ext fun A ↦ hS.2 (T A) A (hProfile A)
  refine ⟨hT.measurable,?_⟩
  calc
    _ = ((openMatrixLaw W (n+1)).map T).restrict S := by
      rw [Measure.restrict_map hT.measurable hS.1,hPre]
    _ = _ := by rw [hT.map_eq]

theorem IsOpenBondEvent.measurePreserving_transpose {S : Set (BandMatrix W (n+1))}
    (hS : IsOpenBondEvent S) :
    MeasurePreserving Matrix.transpose ((openMatrixLaw W (n+1)).restrict S) ((openMatrixLaw W (n+1)).restrict S) :=
  hS.measurePreserving_restrict Matrix.transpose
    ⟨continuous_id.matrix_transpose.measurable,openMatrixLaw_map_transpose W (n+1)⟩
    openBondSquareProfile_transpose

end NHBandPoisson
