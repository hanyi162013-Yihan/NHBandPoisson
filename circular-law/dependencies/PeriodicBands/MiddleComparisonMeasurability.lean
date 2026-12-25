module

public import PeriodicBands.OriginalMiddleExteriorLoss
public import PeriodicBands.MatrixInverseMeasurability

/-! # Measurability of the actual middle comparison, without polar choices -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem frameGramLogVolume_measurable {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :
    Measurable (frameGramLogVolume : Matrix ι κ ℂ → ℝ) := by
  have h : Continuous (fun N : Matrix ι κ ℂ => (N.conjTranspose * N).det.re) := by fun_prop
  exact (Real.measurable_log.comp h.measurable).div_const 2

theorem lowerFrameHeight_measurable {w r : ℕ} :
    Measurable (lowerFrameHeight : Matrix (Fin w) (Fin r) ℂ → ℝ) := by
  change Measurable (fun S : Matrix (Fin w) (Fin r) ℂ => -Real.log (S.conjTranspose * S).det.re / 2)
  have h : Continuous (fun S : Matrix (Fin w) (Fin r) ℂ => (S.conjTranspose * S).det.re) := by fun_prop
  exact (Real.measurable_log.comp h.measurable).neg.div_const 2

theorem matrix_fromRows_measurable {Ω ι κ ν : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix ι ν ℂ) (B : Ω → Matrix κ ν ℂ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => Matrix.fromRows (A x) (B x)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases i with
  | inl i => exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)
  | inr i => exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB)

theorem freshMiddleTransfer_measurable {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (B C Z : Ω → Matrix (Fin w) (Fin w) ℂ) (z : Ω → ℂ)
    (hB : Measurable B) (hC : Measurable C) (hZ : Measurable Z) (hz : Measurable z) :
    Measurable (fun x => freshMiddleTransfer (B x) (C x) (Z x) (z x)) := by
  have hInv := matrix_actual_inverse_measurable.comp hB
  have hMean : Measurable (fun x => z x • (1 : Matrix (Fin w) (Fin w) ℂ)) := hz.smul measurable_const
  unfold freshMiddleTransfer
  exact matrix_fromBlocks_measurable _ _ _ _ measurable_const measurable_const
    (hInv.mul hC).neg (hInv.mul (hZ.sub hMean)).neg

theorem middlePositiveEnergy_measurable {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ}
    (B C Z : Ω → Matrix (Fin w) (Fin w) ℂ) (Q S : Ω → Matrix (Fin w) (Fin r) ℂ)
    (hB : Measurable B) (hC : Measurable C) (hZ : Measurable Z) (hQ : Measurable Q) (hS : Measurable S) :
    Measurable (fun x => middlePositiveEnergy (B x) (C x) (Z x) (Q x) (S x)) := by
  have hEnergy : Continuous (matrixFrobeniusSq : Matrix (Fin w) (Fin w) ℂ → ℝ) := by
    unfold matrixFrobeniusSq
    fun_prop
  exact ((((measurable_const.add (lowerFrameHeight_measurable.comp hQ)).add
    (lowerFrameHeight_measurable.comp hS)).add (hEnergy.measurable.comp hB)).add
    (hEnergy.measurable.comp hC)).add (hEnergy.measurable.comp hZ)

theorem rectangular_matrix_mul_measurable {Ω ι κ ν : Type*} [MeasurableSpace Ω] [Fintype κ]
    (A : Ω → Matrix ι κ ℂ) (B : Ω → Matrix κ ν ℂ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  simp only [Matrix.mul_apply]
  fun_prop

theorem freshMiddleOverlap_measurable {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ}
    (B C Z : Ω → Matrix (Fin w) (Fin w) ℂ) (z : Ω → ℂ)
    (P Q R S : Ω → Matrix (Fin w) (Fin r) ℂ)
    (hB : Measurable B) (hC : Measurable C) (hZ : Measurable Z) (hz : Measurable z)
    (hP : Measurable P) (hQ : Measurable Q) (hR : Measurable R) (hS : Measurable S) :
    Measurable (fun x => ((Matrix.fromRows (R x) (S x)).conjTranspose *
      freshMiddleTransfer (B x) (C x) (Z x) (z x) * Matrix.fromRows (P x) (Q x)).det) := by
  have hIn := matrix_fromRows_measurable P Q hP hQ
  have hOut := matrix_fromRows_measurable R S hR hS
  have hTransfer := freshMiddleTransfer_measurable B C Z z hB hC hZ hz
  have hStar : Continuous (fun W : Matrix (Fin w ⊕ Fin w) (Fin r) ℂ => W.conjTranspose) := by fun_prop
  have hFirst := rectangular_matrix_mul_measurable _ _ (hStar.measurable.comp hOut) hTransfer
  have hProduct := rectangular_matrix_mul_measurable _ _ hFirst hIn
  exact (by fun_prop : Continuous (fun A : Matrix (Fin r) (Fin r) ℂ => A.det)).measurable.comp hProduct

theorem freshMiddleLogRatio_measurable {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ}
    (B C Z : Ω → Matrix (Fin w) (Fin w) ℂ) (z : Ω → ℂ)
    (P Q R S : Ω → Matrix (Fin w) (Fin r) ℂ)
    (hB : Measurable B) (hC : Measurable C) (hZ : Measurable Z) (hz : Measurable z)
    (hP : Measurable P) (hQ : Measurable Q) (hR : Measurable R) (hS : Measurable S) :
    Measurable (fun x => freshMiddleLogRatio (B x) (C x) (Z x) (z x) (P x) (Q x) (R x) (S x)) := by
  have hOut := matrix_fromRows_measurable R S hR hS
  have hTransfer := freshMiddleTransfer_measurable B C Z z hB hC hZ hz
  have hStar : Continuous (fun T : Matrix (Fin w ⊕ Fin w) (Fin w ⊕ Fin w) ℂ => T.conjTranspose) := by fun_prop
  have hNumerator := rectangular_matrix_mul_measurable _ _ (hStar.measurable.comp hTransfer) hOut
  exact (frameGramLogVolume_measurable.comp hNumerator).sub
    (Real.measurable_log.comp ((freshMiddleOverlap_measurable B C Z z P Q R S hB hC hZ hz hP hQ hR hS).norm))

end PeriodicBands
