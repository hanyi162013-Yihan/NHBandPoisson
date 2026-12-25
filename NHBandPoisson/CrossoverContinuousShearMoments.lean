module

public import NHBandPoisson.CrossoverContinuousShearLimit
public import NHBandPoisson.CrossoverShearMomentLimit

/-! The actual continuously weighted cyclic driver has uniform
fourth moments on bounded weight sets. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

set_option maxHeartbeats 5100000 in
theorem exists_crossoverCyclicComplexShear_path_fourth_le (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C>0,∀ {l : ℕ} {q W M H : ℝ},0≤q → q≤1-δ → 0<W →
      0≤M → (l+1:ℝ)/W≤H →
      ∀ (b : Fin (l+1)→Matrix (Fin k) (Fin k) ℂ), (∀ i,‖b i‖≤M) →
      let S := crossoverCyclicProperComplexDriverCovariance k l q W
      let ν := multivariateGaussian (0:EuclideanSpace ℝ (Fin (l+1)×(Fin k×Fin 2))) S
      let T := crossoverGaussianBlockPrefixPath (fun i ↦ gaussianComplexMatrixRealification (b i)ᴴ)
      Integrable (fun z ↦ ‖T z‖^4) ν ∧
        (∫ z,‖T z‖^4 ∂ν)≤C*(M^2*H+1)^2 := by
  let K := Fin k×Fin 2
  let c := 3/(2*min (2/3:ℝ) (2*δ))
  have hc : 0<c := by unfold c; positivity
  obtain ⟨C,hC,J⟩ := exists_integral_norm_crossoverGaussianBlockPrefixPath_fourth_le K K
  refine ⟨C*c^2,by positivity,?_⟩
  intro l q W M H hq hBulk hW hM hH b hb S ν T
  have hH₀ : 0≤H := (by positivity : 0≤(l+1:ℝ)/W).trans hH
  let v := (c/W).toNNReal
  let s := Real.sqrt (c*(M^2*H+1))
  have hs : 0<s := Real.sqrt_pos.mpr (by positivity)
  have hv : (v:ℝ)=c/W := Real.coe_toNNReal _ (by positivity)
  have hv' : (v:ℝ)=3/(2*min (2/3:ℝ) (2*δ)*W) := by rw [hv,div_div]
  obtain ⟨hS,hCov⟩ := crossoverCyclicProperComplexDriver_covariance_bounds k l hq hδ hBulk hW
  rw [← hv'] at hCov
  have hEntry (i : Fin (l+1)) (a j : K) :
      |gaussianComplexMatrixRealification (b i)ᴴ a j|≤M := by
    have hm : ‖(b i)ᴴ a.1 j.1‖≤M :=
      (Matrix.norm_entry_le_entrywise_sup_norm (b i)ᴴ).trans (by simpa only [Matrix.norm_conjTranspose] using hb i)
    unfold gaussianComplexMatrixRealification
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans hm
    · rw [abs_neg]
      exact (Complex.abs_im_le_norm _).trans hm
    · exact (Complex.abs_im_le_norm _).trans hm
  have hScale : (v:ℝ)*M^2*((l+1:ℕ):ℝ)≤s^2 := by
    rw [hv,Nat.cast_succ,show c/W*M^2*(l+1:ℝ)=c*(M^2*((l+1:ℝ)/W)) by ring]
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hH (sq_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)) hc.le
  obtain ⟨hI,hB⟩ := J hS hCov (fun i ↦ gaussianComplexMatrixRealification (b i)ᴴ) hM hEntry hs hScale
  refine ⟨hI,hB.trans_eq ?_⟩
  rw [show s^4=(s^2)^2 by ring,show s^2=c*(M^2*H+1) from Real.sq_sqrt (by positivity),mul_pow,mul_assoc]

end NHBandPoisson
