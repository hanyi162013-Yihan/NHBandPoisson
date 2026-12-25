module

public import NHBandPoisson.ComplexWishartColumnRecursion
public import NHBandPoisson.GammaTiltedLogMoments
public import NHBandPoisson.GaussianRowArrayTranspose

/-! The first pivot, the normalized off-diagonal row and the remaining
Schur complement are independent in the complex Wishart law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal BigOperators ComplexConjugate

namespace NHBandPoisson

def complexWishartSchurExtension {k : ℕ} (r : ℝ) (z : Fin k → ℂ)
    (B : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Fin.cons (Fin.cons (r:ℂ) (fun j ↦ (Real.sqrt r:ℂ) * z j))
    (fun i ↦ Fin.cons ((Real.sqrt r:ℂ) * conj (z i))
      (fun j ↦ conj (z i) * z j + B i j))

theorem continuous_complexWishartSchurExtension (k : ℕ) :
    Continuous (fun p : ℝ × ((Fin k → ℂ) × Matrix (Fin k) (Fin k) ℂ) ↦
      complexWishartSchurExtension p.1 p.2.1 p.2.2) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · exact Complex.continuous_ofReal.comp continuous_fst
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)).mul
      (Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  · exact ((Complex.continuous_conj.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))).add
      ((continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))

private theorem complexWishartColumnGram_aligned {n k : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (z : Fin k → ℂ) (y : Matrix (Fin k) (Fin n) ℂ) :
    complexWishartColumnGram (Fin.cons (alignedGaussianColumn n r) (fun i ↦ Fin.cons (z i) (y i))) =
      complexWishartSchurExtension r z (complexWishartColumnGram y) := by
  have hE : ((Real.sqrt r:ℂ)^2) = r := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hr]
  let X : Matrix (Fin (k+1)) (Fin (n+1)) ℂ :=
    Fin.cons (alignedGaussianColumn n r) (fun i ↦ Fin.cons (z i) (y i))
  ext i j
  change (∑ l, conj (X i l) * X j l) =
    complexWishartSchurExtension r z (complexWishartColumnGram y) i j
  rw [Fin.sum_univ_succ]
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) j) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) j) i
  · simp [X,alignedGaussianColumn,complexWishartSchurExtension,← sq,hE]
  · simp [X,alignedGaussianColumn,complexWishartSchurExtension]
  · simp [X,alignedGaussianColumn,complexWishartSchurExtension,mul_comm]
  · simp [X,complexWishartSchurExtension,complexWishartColumnGram,
      Matrix.transpose_apply,Matrix.conjTranspose_apply,Matrix.mul_apply]

private theorem measurePreserving_wishartRowSplit (n k : ℕ) :
    MeasurePreserving (fun x : Matrix (Fin k) (Fin (n+1)) ℂ ↦
      ((fun j : Fin k ↦ x j 0),(fun (j : Fin k) (i : Fin n) ↦ x j i.succ : Matrix (Fin k) (Fin n) ℂ)))
      (circularGaussianRowArrayLaw (Fin k) (Fin (n+1)) (1/2))
      ((Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))).prod
        (circularGaussianRowArrayLaw (Fin k) (Fin n) (1/2))) := by
  let ν := Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))
  let μ := circularGaussianRowArrayLaw (Fin n) (Fin k) (1/2)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Fin k → ℂ) 0
  have hE : MeasurePreserving E (circularGaussianRowArrayLaw (Fin (n+1)) (Fin k) (1/2))
      (ν.prod μ) := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ν) 0
  have hT := measurePreserving_transpose_circularGaussianRowArray
    (I := Fin k) (J := Fin (n+1)) (1/2)
  have hS := measurePreserving_transpose_circularGaussianRowArray (I := Fin n) (J := Fin k) (1/2)
  let T (x : (Fin k → ℂ) × Matrix (Fin n) (Fin k) ℂ) := (x.1,x.2ᵀ)
  have h : MeasurePreserving T (ν.prod μ)
      (ν.prod (circularGaussianRowArrayLaw (Fin k) (Fin n) (1/2))) := (MeasurePreserving.id ν).prod hS
  exact (h.comp hE).comp hT

set_option maxHeartbeats 1700000 in
theorem lintegral_complexWishartLaw_schur (n k : ℕ)
    {F : Matrix (Fin (k+1)) (Fin (k+1)) ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, F A ∂complexWishartLaw (n+1) (k+1)) =
      ∫⁻ r, (∫⁻ z : Fin k → ℂ, (∫⁻ B, F (complexWishartSchurExtension r z B) ∂complexWishartLaw n k)
        ∂Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))) ∂gammaMeasure (n+1) 1 := by
  rw [lintegral_complexWishartLaw_firstColumn n k hF]
  apply lintegral_congr_ae
  filter_upwards [ae_gammaNatShape_pos n] with r hr
  let ν := Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))
  let μ := circularGaussianRowArrayLaw (Fin k) (Fin n) (1/2)
  let η := circularGaussianRowArrayLaw (Fin k) (Fin (n+1)) (1/2)
  let E (x : Matrix (Fin k) (Fin (n+1)) ℂ) :
      (Fin k → ℂ) × Matrix (Fin k) (Fin n) ℂ :=
    ((fun j ↦ x j 0),(fun j i ↦ x j i.succ))
  have hE : MeasurePreserving E η (ν.prod μ) := measurePreserving_wishartRowSplit n k
  let g (p : (Fin k → ℂ) × Matrix (Fin k) (Fin n) ℂ) :=
    F (complexWishartSchurExtension r p.1 (complexWishartColumnGram p.2))
  have hg : Measurable g := by
    let A (p : (Fin k → ℂ) × Matrix (Fin k) (Fin n) ℂ) :=
      (r,(p.1,complexWishartColumnGram p.2))
    have hA : Measurable A := measurable_const.prodMk
      (measurable_fst.prodMk (continuous_complexWishartColumnGram.measurable.comp measurable_snd))
    exact (hF.comp (continuous_complexWishartSchurExtension k).measurable).comp hA
  have he (x : Matrix (Fin k) (Fin (n+1)) ℂ) :
      F (complexWishartColumnGram (Fin.cons (alignedGaussianColumn n r) x)) = g (E x) := by
    have hh : x = fun j ↦ Fin.cons ((E x).1 j) ((E x).2 j) := by
      funext j i
      refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
    exact congrArg F (by conv_lhs => rw [hh]; exact complexWishartColumnGram_aligned r hr.le _ _)
  simp_rw [he]
  rw [hE.lintegral_comp hg,lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro z
  let A (B : Matrix (Fin k) (Fin k) ℂ) := F (complexWishartSchurExtension r z B)
  have hA : Measurable A :=
    (hF.comp (continuous_complexWishartSchurExtension k).measurable).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (lintegral_map (μ := μ) hA continuous_complexWishartColumnGram.measurable).symm

end NHBandPoisson
