module

public import NHBandPoisson.TraceShiftLaw

/-! The independent scalar component is the actual normalized matrix
trace, and the other component is the original matrix minus that trace. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix NNReal

namespace NHBandPoisson

variable {W L : ℕ}

def matrixMeanTrace (A : BandMatrix W L) : ℂ := meanDiagonal A.diag

def traceCenteredMatrix (A : BandMatrix W L) : BandMatrix W L :=
  A-matrixMeanTrace A • 1

theorem matrixMeanTrace_eq_trace (A : BandMatrix W L) :
    matrixMeanTrace A = (Fintype.card (Site W L):ℂ)⁻¹*A.trace := by
  simp only [matrixMeanTrace,meanDiagonal_eq_scaled_action,traceCoefficient,
    gaussianRowAction,one_mul,Matrix.trace]

theorem continuous_matrixMeanTrace (W L : ℕ) :
    Continuous (matrixMeanTrace (W := W) (L := L)) := by
  have hD : Continuous (Matrix.diag : BandMatrix W L → BandVector W L) :=
    continuous_pi fun j ↦ continuous_id.matrix_elem j j
  exact (continuous_meanDiagonal W L).comp hD

theorem continuous_traceCenteredMatrix (W L : ℕ) :
    Continuous (traceCenteredMatrix (W := W) (L := L)) :=
  continuous_id.sub ((continuous_matrixMeanTrace W L).smul continuous_const)

theorem matrixMeanTrace_add_smul_one (hW : 0 < W) (hL : 0 < L)
    (A : BandMatrix W L) (t : ℂ) :
    matrixMeanTrace (A+t • 1) = matrixMeanTrace A+t := by
  have hN : (Fintype.card (Site W L):ℂ) ≠ 0 := by
    rw [card_site]
    exact_mod_cast (Nat.mul_pos hW hL).ne'
  rw [matrixMeanTrace_eq_trace,matrixMeanTrace_eq_trace,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_one,smul_eq_mul]
  field_simp [hN]

theorem matrixMeanTrace_splitAssemble (d : BandVector W L) (b : OffDiagonalEntry W L → ℂ) :
    matrixMeanTrace (splitAssemble (d,b)) = meanDiagonal d := by
  have hD : (splitAssemble (d,b)).diag = d := by
    funext j
    simp [splitAssemble,assembleOffDiagonal,Matrix.diag]
  rw [matrixMeanTrace,hD]

theorem splitAssemble_centeredDiagonal_eq_traceCenteredMatrix
    (d : BandVector W L) (b : OffDiagonalEntry W L → ℂ) :
    splitAssemble (centeredDiagonal d,b) = traceCenteredMatrix (splitAssemble (d,b)) := by
  rw [traceCenteredMatrix,matrixMeanTrace_splitAssemble]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [splitAssemble,Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    linear_combination centeredDiagonal_add_mean d i
  · simp [splitAssemble,h]

theorem matrixMeanTrace_traceCenteredMatrix (hW : 0 < W) (hL : 0 < L) (A : BandMatrix W L) :
    matrixMeanTrace (traceCenteredMatrix A) = 0 := by
  unfold traceCenteredMatrix
  rw [sub_eq_add_neg,← neg_smul,matrixMeanTrace_add_smul_one hW hL,add_neg_cancel]

theorem ae_matrixMeanTrace_centeredRingLaw (hW : 0 < W) (hL : 0 < L) :
    ∀ᵐ A ∂centeredRingLaw W L, matrixMeanTrace A = 0 := by
  let D := centeredDiagonal (W := W) (ℓ := L)
  let B := BandVector W L × (OffDiagonalEntry W L → ℂ)
  let F (p : B) := splitAssemble (D p.1,p.2)
  have hD := (continuous_centeredDiagonal W L).measurable
  have hF : Measurable F := (continuous_splitAssemble W L).measurable.comp
    ((hD.comp measurable_fst).prodMk measurable_snd)
  have hLaw : centeredRingLaw W L = ((diagonalLaw W L).prod (offDiagonalLaw W L)).map F := by
    rw [centeredRingLaw,centeredDiagonalLaw,← Measure.map_id (μ := offDiagonalLaw W L),
      Measure.map_prod_map _ _ hD measurable_id, Measure.map_map (continuous_splitAssemble W L).measurable
        (hD.prodMap measurable_id), Measure.map_id]
    rfl
  change ∀ᵐ A ∂centeredRingLaw W L, matrixMeanTrace A ∈ ({0}:Set ℂ)
  rw [hLaw,ae_map_iff hF.aemeasurable
    ((continuous_matrixMeanTrace W L).measurable (measurableSet_singleton (0:ℂ)))]
  exact ae_of_all _ fun p ↦ by
    change matrixMeanTrace (splitAssemble (centeredDiagonal p.1,p.2)) = 0
    rw [splitAssemble_centeredDiagonal_eq_traceCenteredMatrix,matrixMeanTrace_traceCenteredMatrix hW hL]

theorem matrixMeanTrace_cutPeriodicWrap (A : BandMatrix W L) :
    matrixMeanTrace (cutPeriodicWrap A) = matrixMeanTrace A := by
  have h : (cutPeriodicWrap A).diag = A.diag := by funext j; simp [cutPeriodicWrap,OpenAdjacent,Matrix.diag]
  simp only [matrixMeanTrace,h]

theorem ae_matrixMeanTrace_centeredOpenLaw (hW : 0 < W) (hL : 0 < L) :
    ∀ᵐ A ∂centeredOpenLaw W L, matrixMeanTrace A = 0 := by
  change ∀ᵐ A ∂centeredOpenLaw W L, matrixMeanTrace A ∈ ({0}:Set ℂ)
  rw [centeredOpenLaw,ae_map_iff (continuous_cutPeriodicWrap W L).measurable.aemeasurable
    ((continuous_matrixMeanTrace W L).measurable (measurableSet_singleton (0:ℂ)))]
  exact (ae_matrixMeanTrace_centeredRingLaw hW hL).mono fun A hA ↦ by
    rw [matrixMeanTrace_cutPeriodicWrap]
    exact hA

theorem map_matrixMeanTrace_traceCenteredMatrix_addTraceShift
    (hW : 0 < W) (hL : 0 < L) (γ : Measure ℂ) [IsProbabilityMeasure γ]
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ A ∂μ, matrixMeanTrace A = 0) :
    ((γ.prod μ).map addScalarMatrix).map (fun A ↦ (matrixMeanTrace A,traceCenteredMatrix A)) =
      γ.prod μ := by
  have hF := ((continuous_matrixMeanTrace W L).prodMk (continuous_traceCenteredMatrix W L)).measurable
  rw [Measure.map_map hF (continuous_addScalarMatrix W L).measurable]
  conv_rhs => rw [← Measure.map_id (μ := γ.prod μ)]
  apply Measure.map_congr
  have hS : MeasurePreserving (Prod.snd : ℂ × BandMatrix W L → BandMatrix W L) (γ.prod μ) μ :=
    measurePreserving_snd
  filter_upwards [hS.quasiMeasurePreserving.ae hμ] with p hp
  have h : matrixMeanTrace (addScalarMatrix p) = p.1 := by
    rw [addScalarMatrix,matrixMeanTrace_add_smul_one hW hL,hp,zero_add]
  change (matrixMeanTrace (addScalarMatrix p),traceCenteredMatrix (addScalarMatrix p)) = p
  rw [traceCenteredMatrix,h,addScalarMatrix,add_sub_cancel_right]

theorem matrixLaw_map_meanTrace_traceCenteredMatrix (hW : 0 < W) (hL : 0 < L) :
    (matrixLaw W L).map (fun A ↦ (matrixMeanTrace A,traceCenteredMatrix A)) =
      (circularGaussian (traceShiftVariance W L)).prod (centeredRingLaw W L) := by
  rw [matrixLaw_eq_map_independentTraceShift hW hL]
  exact map_matrixMeanTrace_traceCenteredMatrix_addTraceShift hW hL _ _
    (ae_matrixMeanTrace_centeredRingLaw hW hL)

theorem openMatrixLaw_map_meanTrace_traceCenteredMatrix (hW : 0 < W) (hL : 0 < L) :
    (openMatrixLaw W L).map (fun A ↦ (matrixMeanTrace A,traceCenteredMatrix A)) =
      (circularGaussian (traceShiftVariance W L)).prod (centeredOpenLaw W L) := by
  rw [openMatrixLaw_eq_map_independentTraceShift hW hL]
  exact map_matrixMeanTrace_traceCenteredMatrix_addTraceShift hW hL _ _
    (ae_matrixMeanTrace_centeredOpenLaw hW hL)

end NHBandPoisson

