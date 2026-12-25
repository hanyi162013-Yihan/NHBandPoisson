module

public import NHBandPoisson.CrossoverFrozenLogPathBound

/-! The additive Gaussian diagonals give uniform exponential moments
for the logarithmic row-weight paths on bounded crossover windows. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

set_option maxHeartbeats 6400000 in
theorem exists_integral_exp_crossoverFrozenLogPath_le
    {δ H t : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hH : 0<H) (ht : 0<t) (k : ℕ) :
    ∃ C>0,∀ (l : ℕ) {q W : ℝ},0≤q → q≤1-δ → 0<W → (l+1:ℝ)/W≤H →
      let μ : Measure F[k,l] := Measure.pi (fun _ ↦ quadraticRingGaussianIncrementLaw q W l)
      let E (f : F[k,l]) := Real.exp (t*‖(crossoverPositiveShearFrozenPaths k l f).1‖)
      Integrable E μ ∧ (∫ f,E f ∂μ)≤C := by
  obtain ⟨C,hC,h⟩ := exists_integral_exp_ginibreFrameDiagonalPathSize_le hδ hδ'
    (c:=t*Real.sqrt H) (mul_pos ht (Real.sqrt_pos.mpr hH)) k
  refine ⟨C,hC,?_⟩
  intro l q W hq hBulk hW hRatio μ E
  let ν := ginibrePositiveFrameTangentGaussian (k+1) l q W
  let ρ : Measure (GinibreTangentShearComponent k→RingIncrements (l+1)) :=
    Measure.pi (fun _ ↦ quadraticRingGaussianIncrementLaw q W l)
  let f (x : U[k,l]) : F[k,l] := (ginibreTangentRowSplit k l x).1
  let M (x : U[k,l]) := Real.exp ((t*Real.sqrt H)*ginibreFrameDiagonalPathSize W x)
  have hf : MeasurePreserving f ν μ :=
    (measurePreserving_fst (μ:=μ) (ν:=ρ)).comp (measurePreserving_ginibreTangentRowSplit k l q W)
  have hE : Measurable E := Real.measurable_exp.comp
    (((measurable_crossoverPositiveShearFrozenPaths k l).fst.norm).const_mul t)
  have hle (x : U[k,l]) : E (f x)≤M x := by
    apply Real.exp_le_exp.mpr
    have hPath := norm_crossoverPositiveShearFrozenLogPath_le hW x
    dsimp only at hPath
    have hN := ginibreFrameDiagonalPathSize_nonneg W x
    have hScale := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRatio) hN
    change t*‖(crossoverPositiveShearFrozenPaths k l (f x)).1‖≤_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPath.trans hScale) ht.le
  obtain ⟨hMI,hMB⟩ := h hq hBulk hW l
  have hi : Integrable (E ∘ f) ν := hMI.mono' (hE.comp hf.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      change ‖E (f x)‖≤M x
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hle x)
  have hMI' : Integrable M ν := hMI
  have hMB' : (∫ x,M x ∂ν)≤C := hMB
  rw [← hf.map_eq]
  refine ⟨(integrable_map_measure hE.aestronglyMeasurable hf.measurable.aemeasurable).mpr hi,?_⟩
  rw [integral_map hf.measurable.aemeasurable hE.aestronglyMeasurable]
  exact (integral_mono hi hMI' hle).trans hMB'

end NHBandPoisson
