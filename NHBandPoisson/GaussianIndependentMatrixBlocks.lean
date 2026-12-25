module

public import NHBandPoisson.RectangularGaussianMatrixLaw
public import NHBandPoisson.DependentRowProduct
public import NHBandPoisson.GaussianMatrixMomentDual

/-! Independent copies of a Gaussian matrix image form a single block matrix image. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "E" => EuclideanSpace ℝ I
local notation "V" => EuclideanSpace ℝ (I × K)

def gaussianRepeatedBlock (A : Matrix I I ℝ) : Matrix (I × K) (I × K) ℝ :=
  fun i j ↦ if i.2=j.2 then A i.1 j.1 else 0

def gaussianFlattenBlocks (x : K → E) : V :=
  WithLp.toLp 2 (fun p ↦ x p.2 p.1)

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem measurable_gaussianFlattenBlocks : Measurable (gaussianFlattenBlocks (I:=I) (K:=K)) :=
  (MeasurableEquiv.toLp 2 ((I × K) → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun p ↦ (EuclideanSpace.proj (𝕜:=ℝ) p.1).continuous.measurable.comp
      (measurable_pi_apply p.2))

omit [DecidableEq I] [DecidableEq K] in
private theorem measurePreserving_splitStdGaussian :
    MeasurePreserving (fun x : V ↦ fun p : K ↦ WithLp.toLp 2 (fun i : I ↦ x (i,p)))
      (stdGaussian V) (Measure.pi (fun _ : K ↦ stdGaussian E)) := by
  let γ := gaussianReal 0 1
  let a := MeasurableEquiv.toLp 2 ((I × K) → ℝ)
  let b := MeasurableEquiv.toLp 2 (I → ℝ)
  let c := MeasurableEquiv.curry K I ℝ
  let d := MeasurableEquiv.piCongrLeft (fun _ : K × I ↦ ℝ) (Equiv.prodComm I K)
  have ha : MeasurePreserving a (Measure.pi (fun _ : I × K ↦ γ)) (stdGaussian V) :=
    ⟨a.measurable,map_pi_eq_stdGaussian⟩
  have hb : MeasurePreserving b (Measure.pi (fun _ : I ↦ γ)) (stdGaussian E) :=
    ⟨b.measurable,map_pi_eq_stdGaussian⟩
  have hc := measurePreserving_curry_const (I:=K) (J:=I) γ
  have hd : MeasurePreserving d (Measure.pi (fun _ : I × K ↦ γ))
      (Measure.pi (fun _ : K × I ↦ γ)) :=
    measurePreserving_piCongrLeft (fun _ : K × I ↦ γ) (Equiv.prodComm I K)
  have hP := measurePreserving_pi _ _ (fun _ : K ↦ hb)
  exact hP.comp (hc.comp (hd.comp (ha.symm a)))

theorem rectangularEuclideanLinear_gaussianRepeatedBlock_apply (A : Matrix I I ℝ) (x : V)
    (i : I) (p : K) :
    rectangularEuclideanLinear (gaussianRepeatedBlock (K:=K) A) x (i,p) =
      rectangularEuclideanLinear A (WithLp.toLp 2 (fun j : I ↦ x (j,p))) i := by
  simp [rectangularEuclideanLinear_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    gaussianRepeatedBlock]

theorem map_gaussianFlattenBlocks_pi_stdGaussian_map (A : Matrix I I ℝ) :
    (Measure.pi (fun _ : K ↦ (stdGaussian E).map (rectangularEuclideanLinear A))).map
        (gaussianFlattenBlocks (I:=I) (K:=K)) =
      (stdGaussian V).map (rectangularEuclideanLinear (gaussianRepeatedBlock (K:=K) A)) := by
  let ν := stdGaussian V
  let η := stdGaussian E
  let f (x : V) (p : K) : E := WithLp.toLp 2 (fun i : I ↦ x (i,p))
  let g (x : K → E) (p : K) : E := rectangularEuclideanLinear A (x p)
  let h := gaussianFlattenBlocks (I:=I) (K:=K)
  have hf : MeasurePreserving f ν (Measure.pi (fun _ : K ↦ η)) :=
    measurePreserving_splitStdGaussian
  have hg : Measurable g := measurable_pi_iff.mpr fun p ↦
    (rectangularEuclideanLinear A).continuous.measurable.comp (measurable_pi_apply p)
  have hh : Measurable h := measurable_gaussianFlattenBlocks
  have hLaw : (Measure.pi (fun _ : K ↦ η)).map g =
      Measure.pi (fun _ : K ↦ η.map (rectangularEuclideanLinear A)) :=
    Measure.pi_map_pi (fun _ ↦ (rectangularEuclideanLinear A).continuous.measurable.aemeasurable)
  change (Measure.pi (fun _ : K ↦ η.map (rectangularEuclideanLinear A))).map h=_
  rw [← hLaw,← hf.map_eq,Measure.map_map hg hf.measurable,
    Measure.map_map hh (hg.comp hf.measurable)]
  congr 1
  funext x
  apply PiLp.ext
  rintro ⟨i,p⟩
  exact (rectangularEuclideanLinear_gaussianRepeatedBlock_apply A x i p).symm

theorem norm_rectangularEuclideanLinear_gaussianRepeatedBlock_le
    (A : Matrix I I ℝ) {a : ℝ} (ha : 0≤a)
    (hRow : ∀ i, ∑ j, |A i j|≤a) (hCol : ∀ j, ∑ i, |A i j|≤a) :
    ‖rectangularEuclideanLinear (gaussianRepeatedBlock (K:=K) A)‖≤a := by
  apply norm_rectangularEuclideanLinear_le_of_sum_abs _ ha
  · rintro ⟨i,p⟩
    simpa [gaussianRepeatedBlock,Fintype.sum_prod_type,apply_ite] using hRow i
  · rintro ⟨j,p⟩
    simpa [gaussianRepeatedBlock,Fintype.sum_prod_type,apply_ite] using hCol j

end NHBandPoisson
