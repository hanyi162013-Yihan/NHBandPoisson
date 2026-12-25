module

public import NHBandPoisson.RevisedOpenNormalized

/-! The full normalized residual as a product of independent affine
rows. The selected unused row lets us reuse existing cofactor moments
on every retained row without imposing a fixed deletion. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Matrix ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def unused (r : Site W (n+1)) : Site W (n+1) :=
  (if r.1=0 then Fin.last n else 0,r.2)

theorem ne_unused (hn : 0<n) (r : Site W (n+1)) : r≠unused r := by
  intro he
  have h := congrArg Prod.fst he
  by_cases hr : r.1=0
  · simp [unused,hr] at h
    exact hn.ne' h
  · simp [unused,hr] at h

def baseRow (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) :=
  openArbitraryNormalizedAffineRow a (unused r) z μ r

def baseMoment (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) :=
  openArbitraryNormalizedMoment a (unused r) z μ r

def baseMean (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (r c : Site W (n+1)) :=
  openPathSelectColumn a μ r c
    (kernelCofactorRowMean z (alignedVector a μ) (Fin.last n,a) (unused r) r)

theorem normalized_rows (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (y : OpenKernelRows W (n+1)) :
    normalized a μ (openKernelFullResidual (alignedVector a μ)
      (shiftedBandMatrix (assembleOpenKernelRowsFull y) z))=
      Matrix.of (fun r ↦ baseRow a z μ r (y r)) := by
  ext r c
  have h := normalizedOpenCofactor_eq_arbitraryRows a (unused r) z μ hμ y
  have he := congrArg (fun B : BandMatrix W (n+1) ↦ B r c) h
  simp only [Matrix.updateRow_ne (ne_unused hn r)] at he
  exact he

theorem baseRow_integral (hn : 0<n) (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (r c : Site W (n+1)) :
    Integrable (fun y ↦ baseRow a z μ r y c) (openKernelGaussianRows r) ∧
    (∫ y,baseRow a z μ r y c ∂openKernelGaussianRows r)=baseMean a z μ r c := by
  let v := alignedVector a μ
  let i := (Fin.last n,a)
  let g := kernelCofactorRowCoeff v (unused r) r
  let m := kernelCofactorRowMean z v i (unused r) r
  let σ := (6*(W:ℝ≥0))⁻¹
  have hint (j : Site W (n+1)) : Integrable (fun y ↦ gaussianRowAction (g j) y + m j)
      (openKernelGaussianRows r) := (memLp_two_gaussianRowAffine σ (g j) (m j)).integrable (by norm_num)
  have he (j : Site W (n+1)) : (∫ y,gaussianRowAction (g j) y+m j ∂openKernelGaussianRows r)=m j := by
    unfold openKernelGaussianRows
    rw [integral_add ((memLp_two_gaussianRowAction σ (g j)).integrable (by norm_num)) (integrable_const _),
      integral_gaussianRowAction]
    simp
  simp only [baseRow,openArbitraryNormalizedAffineRow,ite_eq_right (ne_unused hn r),
    baseMean,openPathSelectColumn,kernelCofactorAffineRow]
  cases hd : openPathColumnSource a μ r c with
  | none => simp
  | some p =>
    rcases p with ⟨j,s⟩
    exact ⟨(hint j).const_mul _,(integral_const_mul _ _).trans (congrArg (fun t ↦ (s:ℂ)*t) (he j))⟩

def insertedRow (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (u : BandVector W (n+1))
    (r : Site W (n+1)) (y : OpenKernelActive r → ℂ) (c : Site W (n+1)) :=
  if c=(Fin.last n,a) then u r else baseRow a z μ r y c

def insertedMoment (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ) (u : BandVector W (n+1))
    (r : Site W (n+1)) : BandMatrix W (n+1) :=
  let i := (Fin.last n,a)
  Matrix.of (fun c e ↦ if c=i then u r * conj (if e=i then u r else baseMean a z μ r e)
    else if e=i then baseMean a z μ r c * conj (u r) else baseMoment a z μ r c e)

theorem insertedRow_integral (hn : 0<n) (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (u : BandVector W (n+1)) (r c e : Site W (n+1)) :
    let row := insertedRow a z μ u r
    Integrable (fun y ↦ row y c * conj (row y e)) (openKernelGaussianRows r) ∧
    (∫ y,row y c * conj (row y e) ∂openKernelGaussianRows r)=insertedMoment a z μ u r c e := by
  let : IsProbabilityMeasure (openKernelGaussianRows r) := by
    unfold openKernelGaussianRows
    infer_instance
  have hc := baseRow_integral hn a z μ r c
  have he := baseRow_integral hn a z μ r e
  simp only [insertedRow,insertedMoment,Matrix.of_apply]
  split_ifs
  · exact ⟨integrable_const _,by simp⟩
  · have hcon : Integrable (fun y ↦ conj (baseRow a z μ r y e)) (openKernelGaussianRows r) := by
      refine he.1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable he.1.aestronglyMeasurable) ?_
      exact ae_of_all _ fun _ ↦ (Complex.norm_conj _).le
    refine ⟨hcon.const_mul _,?_⟩
    rw [integral_const_mul,integral_conj,he.2]
  · refine ⟨hc.1.mul_const _,?_⟩
    rw [integral_mul_const,hc.2]
  · exact ⟨integrable_openArbitraryNormalizedAffineRow a _ z μ r c e,
      integral_openArbitraryNormalizedAffineRow a _ z μ r c e⟩

end NHBandPoisson.RevisedOpen
