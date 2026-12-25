module

public import NHBandPoisson.CrossoverCofactorRowMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Under the centered conditional row law, the mixed cofactor
expectation gives a positive measure on the omitted row. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : I→Type*} [∀ i, MeasurableSpace (Ω i)]

def crossoverBorderedRow (j : I) (r : ∀ i, Ω i→I→ℂ) (a : I→ℂ)
    (i : I) (x : Ω i) (k : I) : ℂ :=
  if k=j then a i else r i x k

def crossoverBorderedMatrix (j : I) (r : ∀ i, Ω i→I→ℂ) (a : I→ℂ)
    (x : ∀ i, Ω i) : Matrix I I ℂ :=
  Matrix.of fun i k ↦ crossoverBorderedRow j r a i (x i) k

omit [Fintype I] in
private theorem integrable_crossoverBordered_mixed_row
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : I) (r : ∀ i, Ω i→I→ℂ) (a b : I→ℂ)
    (hFirst : ∀ i k, Integrable (fun x ↦ r i x k) (μ i))
    (hSecond : ∀ i k l, Integrable (fun x ↦ r i x k*conj (r i x l)) (μ i)) :
    ∀ i k l, Integrable (fun x ↦ crossoverBorderedRow j r a i x k*
      conj (crossoverBorderedRow j r b i x l)) (μ i) := by
  intro i k l
  by_cases hk : k=j <;> by_cases hl : l=j
  · simpa only [crossoverBorderedRow,hk,hl,↓reduceIte] using
      (integrable_const (μ:=μ i) (a i*conj (b i)))
  · have h : Integrable (fun x ↦ conj (r i x l)) (μ i) :=
      (Complex.conjCLE.integrable_comp_iff).mpr (hFirst i l)
    simpa only [crossoverBorderedRow,hk,hl,↓reduceIte] using h.const_mul (a i)
  · simpa only [crossoverBorderedRow,hk,hl,↓reduceIte] using
      (hFirst i k).mul_const (conj (b i))
  · simpa only [crossoverBorderedRow,hk,hl,↓reduceIte] using hSecond i k l

omit [Fintype I] in
private theorem crossoverBordered_mixed_row_eq
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : I) (r : ∀ i, Ω i→I→ℂ) (a b : I→ℂ)
    (hZero : ∀ i k, (∫ x,r i x k ∂μ i)=0) :
    (fun i ↦ Matrix.of fun k l ↦ ∫ x,crossoverBorderedRow j r a i x k*
      conj (crossoverBorderedRow j r b i x l) ∂μ i) =
      crossoverCofactorRowMoment j
        (fun i ↦ Matrix.of fun k l ↦ ∫ x,r i x k*conj (r i x l) ∂μ i)
        (fun i ↦ a i*conj (b i)) := by
  funext i
  ext k l
  by_cases hk : k=j <;> by_cases hl : l=j <;>
    simp [crossoverBorderedRow,crossoverCofactorRowMoment,hk,hl,integral_const_mul,
      integral_mul_const,integral_conj,hZero]

theorem integral_crossoverBorderedDet_mul_conj_eq_diagonal
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : I) (r : ∀ i, Ω i→I→ℂ) (a b : I→ℂ)
    (hFirst : ∀ i k, Integrable (fun x ↦ r i x k) (μ i))
    (hSecond : ∀ i k l, Integrable (fun x ↦ r i x k*conj (r i x l)) (μ i))
    (hZero : ∀ i k, (∫ x,r i x k ∂μ i)=0) :
    (∫ x : ∀ i,Ω i,(crossoverBorderedMatrix j r a x).det*
      conj ((crossoverBorderedMatrix j r b x).det) ∂Measure.pi μ) =
      ∑ i,a i*conj (b i)*
        ((∫ x : ∀ p,Ω p,‖(crossoverBorderedMatrix j r (Pi.single i 1) x).det‖^2
          ∂Measure.pi μ):ℝ) := by
  let M (i : I) : Matrix I I ℂ := Matrix.of fun k l ↦ ∫ x,r i x k*conj (r i x l) ∂μ i
  have hMixed (a b : I→ℂ) :
      (∫ x : ∀ i,Ω i,(crossoverBorderedMatrix j r a x).det*
        conj ((crossoverBorderedMatrix j r b x).det) ∂Measure.pi μ) =
        determinantMoment (crossoverCofactorRowMoment j M (fun i ↦ a i*conj (b i))) := by
    unfold crossoverBorderedMatrix
    rw [integral_det_mul_conj_eq_determinantMoment μ _ _
        (integrable_crossoverBordered_mixed_row μ j r a b hFirst hSecond),
      crossoverBordered_mixed_row_eq μ j r a b hZero]
  rw [hMixed a b,determinantMoment_crossoverCofactorRowMoment_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : I→ℂ := Pi.single i 1
  have he (p : I) : e p*conj (e p)=e p := by
    by_cases h : p=i
    · subst p
      simp [e]
    · simp [e,Pi.single_eq_of_ne h]
  have he' : (fun p ↦ e p*conj (e p))=e := funext he
  have h := hMixed e e
  rw [he'] at h
  change a i*conj (b i)*determinantMoment (crossoverCofactorRowMoment j M e)=_
  rw [← h]
  simp only [Complex.mul_conj',← Complex.ofReal_pow,← integral_complex_ofReal]
  rfl

/-- Each coefficient of the diagonal formula is a nonnegative real
squared minor expectation. -/
theorem crossoverBorderedCofactorWeight_nonneg
    (μ : ∀ i, Measure (Ω i)) (j : I) (r : ∀ i, Ω i→I→ℂ) (i : I) :
    0≤∫ x : ∀ p,Ω p,‖(crossoverBorderedMatrix j r (Pi.single i 1) x).det‖^2
      ∂Measure.pi μ := integral_nonneg fun _ ↦ sq_nonneg _

theorem integrable_sq_norm_crossoverBorderedDet
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : I) (r : ∀ i, Ω i→I→ℂ) (a : I→ℂ)
    (hFirst : ∀ i k, Integrable (fun x ↦ r i x k) (μ i))
    (hSecond : ∀ i k l, Integrable (fun x ↦ r i x k*conj (r i x l)) (μ i)) :
    Integrable (fun x ↦ ‖(crossoverBorderedMatrix j r a x).det‖^2) (Measure.pi μ) := by
  have h := integrable_det_mul_conj_of_rows μ (crossoverBorderedRow j r a)
    (crossoverBorderedRow j r a) (integrable_crossoverBordered_mixed_row μ j r a a hFirst hSecond)
  have hEq (x : ∀ i,Ω i) :
      ‖(crossoverBorderedMatrix j r a x).det*conj ((crossoverBorderedMatrix j r a x).det)‖ =
        ‖(crossoverBorderedMatrix j r a x).det‖^2 := by
    simp only [norm_mul,Complex.norm_conj,pow_two]
  exact h.norm.congr (Filter.Eventually.of_forall hEq)

end NHBandPoisson
