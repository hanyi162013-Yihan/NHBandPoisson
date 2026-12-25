module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A Gaussian squared after shifting has a uniform interval
probability bound proportional to the square root of interval length. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def gaussianRealDensityUpperBound (v : ℝ≥0) : ℝ :=
  (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹

theorem gaussianPDFReal_le_densityUpperBound (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ gaussianRealDensityUpperBound v := by
  rw [gaussianPDFReal_def]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem gaussianReal_Icc_le_densityUpperBound_mul (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l ≤ r) :
    gaussianReal m v (Icc l r) ≤ ENNReal.ofReal (gaussianRealDensityUpperBound v*(r-l)) := by
  rw [gaussianReal_apply_eq_integral _ hv]
  apply ENNReal.ofReal_le_ofReal
  have hFin : IsFiniteMeasure (volume.restrict (Icc l r)) := ⟨by
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  calc
    _ ≤ ∫ _ in Icc l r, gaussianRealDensityUpperBound v :=
      integral_mono_ae (integrable_gaussianPDFReal _ _).restrict (integrable_const _)
        (ae_of_all _ fun x ↦ gaussianPDFReal_le_densityUpperBound m v x)
    _ = _ := by
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),smul_eq_mul,mul_comm]

set_option maxHeartbeats 13000000 in
theorem gaussianReal_quadratic_Ioc_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : ℝ} (hA : 0 < A) (b d x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianReal m v ((fun y : ℝ ↦ A*(y-b)^2+d) ⁻¹' Ioc x (x+ε)) ≤
      ENNReal.ofReal (2*gaussianRealDensityUpperBound v*Real.sqrt (ε/A)) := by
  let G := gaussianReal m v
  let c := gaussianRealDensityUpperBound v
  have hc : 0 ≤ c := by unfold c gaussianRealDensityUpperBound; positivity
  let s := (x-d)/A
  let t := (x+ε-d)/A
  let S := (fun y : ℝ ↦ A*(y-b)^2+d) ⁻¹' Ioc x (x+ε)
  have hD : t-s = ε/A := by dsimp [s,t]; rw [← sub_div]; congr 1; ring
  have hSt (y : ℝ) (hy : y ∈ S) : s < (y-b)^2 ∧ (y-b)^2 ≤ t := by
    have hy' : x < A*(y-b)^2+d ∧ A*(y-b)^2+d ≤ x+ε := hy
    exact ⟨(div_lt_iff₀ hA).mpr (by linarith [hy'.1]),
      (le_div_iff₀ hA).mpr (by linarith [hy'.2])⟩
  change G S ≤ ENNReal.ofReal (2*c*Real.sqrt (ε/A))
  by_cases ht : 0 ≤ t
  · let L := Real.sqrt (max 0 s)
    let R := Real.sqrt t
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hLt : L ≤ R := Real.sqrt_le_sqrt (max_le ht (by linarith [div_nonneg hε hA.le]))
    have hL₂ : L^2 = max 0 s := Real.sq_sqrt (le_max_left _ _)
    have hR₂ : R^2 = t := Real.sq_sqrt ht
    have hDiff : R-L ≤ Real.sqrt (ε/A) := by
      rw [← sq_le_sq₀ (sub_nonneg.mpr hLt) (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg hε hA.le),← hD]
      have hM := mul_nonneg hL (sub_nonneg.mpr hLt)
      have hs := le_max_right (0:ℝ) s
      nlinarith [hL₂,hR₂]
    let I := Icc (b-R) (b-L)
    let J := Icc (b+L) (b+R)
    have hSub : S ⊆ I ∪ J := by
      intro y hy
      obtain ⟨hy₁,hy₂⟩ := hSt y hy
      have hLower : L ≤ |y-b| := by
        rw [← sq_le_sq₀ hL (abs_nonneg _),hL₂,sq_abs]
        exact max_le (sq_nonneg _) hy₁.le
      have hUpper : |y-b| ≤ R := by
        rw [← sq_le_sq₀ (abs_nonneg _) hR,sq_abs,hR₂]
        exact hy₂
      rcases le_total y b with h | h
      · left
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at hLower hUpper
        exact ⟨by linarith,by linarith⟩
      · right
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hLower hUpper
        exact ⟨by linarith,by linarith⟩
    have hI : G I ≤ ENNReal.ofReal (c*(R-L)) := by
      have h := gaussianReal_Icc_le_densityUpperBound_mul m hv (show b-R ≤ b-L by linarith)
      rwa [show b-L-(b-R) = R-L by ring] at h
    have hJ : G J ≤ ENNReal.ofReal (c*(R-L)) := by
      have h := gaussianReal_Icc_le_densityUpperBound_mul m hv (show b+L ≤ b+R by linarith)
      rwa [show b+R-(b+L) = R-L by ring] at h
    calc
      G S ≤ G I+G J := (measure_mono hSub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (c*(R-L))+ENNReal.ofReal (c*(R-L)) := add_le_add hI hJ
      _ = ENNReal.ofReal (2*c*(R-L)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hc (sub_nonneg.mpr hLt)) (mul_nonneg hc (sub_nonneg.mpr hLt))]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hDiff (by positivity))
  · have he : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      ht ((sq_nonneg (y-b)).trans (hSt y hy).2)
    rw [he,measure_empty]
    exact zero_le

end NHBandPoisson
