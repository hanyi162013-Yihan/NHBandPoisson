module

public import NHBandPoisson.CrossoverRankOneScalarCorrectionExpansion
public import NHBandPoisson.CrossoverScalarLowerAngularLogLimit

/-! The lower-order angular logarithm in physical coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverReferenceLowerAngularLimit (q τ : ℝ) : ℝ :=
  let V := crossoverScalarInfiniteVariance q
  τ*((2/9)*V+(1/9)*(crossoverScalarARParameter q*V))

def crossoverReferenceLowerAngularError {l : ℕ} (q W d c : ℝ) (x : Fin (l+1) → ℝ) : ℝ :=
  let y i := crossoverRankOneScalarReference q W x i+d
  if ∀ i, |y i|≤1/4 then ‖crossoverRankOneAngularLogSum y+(c:ℂ)‖ else 0

theorem integrable_crossoverReferenceLowerAngularError {l : ℕ} (q W d c : ℝ) :
    Integrable (crossoverReferenceLowerAngularError (l:=l) q W d c) (crossoverGaussianBlockLaw (l+1)) := by
  let L := l+1
  let y (x : Fin L → ℝ) (i : Fin L) := crossoverRankOneScalarReference q W x i+d
  let A := {x : Fin L → ℝ | ∀ i, |y x i|≤1/4}
  let hY : Continuous y := continuous_pi fun i ↦
    ((continuous_apply i).comp (continuous_crossoverRankOneScalarReference q W)).add_const d
  have hA : MeasurableSet A := by
    change MeasurableSet {x : Fin L → ℝ | ∀ i, |y x i|≤1/4}
    rw [show {x : Fin L → ℝ | ∀ i, |y x i|≤1/4}=
        ⋂ i : Fin L, {x | |y x i|≤1/4} by ext x; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (((continuous_apply i).comp hY).abs.measurable) measurable_const
  have hLog : Measurable (crossoverRankOneAngularLogSum (L:=L)) := by
    unfold crossoverRankOneAngularLogSum crossoverRankOneAngularFactor
    fun_prop
  let E (x : Fin L → ℝ) := ‖crossoverRankOneAngularLogSum (y x)+(c:ℂ)‖
  have hE : Measurable E := ((hLog.comp hY.measurable).add_const _).norm
  have hId : crossoverReferenceLowerAngularError (l:=l) q W d c=A.indicator E := by
    funext x
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx]
      exact ite_eq_left hx
    · rw [Set.indicator_of_notMem hx]
      exact ite_eq_right hx
  have hBound (x : Fin L → ℝ) (hx : x∈A) : E x≤(2004+1)*(L:ℝ)+|c| := by
    let e := (finRotate L).symm
    let Q (i : Fin L) := crossoverScalarActionQuadratic 0 (y x (e i)) (y x i)
    let S := crossoverRankOneAngularLogSum (y x)
    have hA' : ∀ i, |y x i|≤1/4 := hx
    have h := norm_sum_crossoverAngularLogQuadraticError_le e (y x) hA'
    simp only [Finset.sum_add_distrib,← Complex.ofReal_sum] at h
    have hQ (i : Fin L) : |Q i|≤1 := by
      have hp := hA' (e i)
      have hq := hA' i
      have hp2 : |y x (e i)|^2≤(1/4:ℝ)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hp 2
      have hq2 : |y x i|^2≤(1/4:ℝ)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hq 2
      have hpq := mul_le_mul hp hq (abs_nonneg _) (by norm_num : (0:ℝ)≤1/4)
      unfold Q crossoverScalarActionQuadratic
      have h' := abs_add_le ((2-(0:ℝ))/18*((y x (e i))^2+(y x i)^2))
        ((1-2*(0:ℝ))/9*y x (e i)*y x i)
      refine h'.trans ?_
      simp only [abs_mul,abs_of_nonneg (by positivity : 0≤(y x (e i))^2+(y x i)^2),
        sq_abs] at h' hp2 hq2
      rw [abs_mul,abs_of_nonneg (by positivity),abs_mul,abs_mul]
      rw [abs_of_nonneg (show 0≤(y x (e i))^2+(y x i)^2 by positivity)]
      norm_num
      linarith only [hp2,hq2,hpq]
    have hQ' : ‖((∑ i, Q i:ℝ):ℂ)‖≤(L:ℝ) := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hQ i).trans_eq ?_)
      simp
    have hY' : (∑ i, |y x i|^3)≤(L:ℝ) := by
      refine (Finset.sum_le_sum fun i _ ↦ (pow_le_pow_left₀ (abs_nonneg _) (hA' i) 3).trans
        (by norm_num : (1/4:ℝ)^3≤1)).trans_eq ?_
      simp
    change ‖S+↑c‖≤_
    rw [show S+↑c=(S+((∑ i, Q i:ℝ):ℂ)) + (↑c-((∑ i, Q i:ℝ):ℂ)) by ring]
    refine (norm_add_le _ _).trans ?_
    have h' := norm_sub_le (c:ℂ) ((∑ i, Q i:ℝ):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h'
    change ‖S+((∑ i, Q i:ℝ):ℂ)‖≤2004*(∑ i, |y x i|^3) at h
    linarith only [h,h',hQ',hY']
  rw [hId]
  apply (integrable_const ((2004+1)*(L:ℝ)+|c|)).mono' (hE.indicator hA).aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x∈A
  · rw [Set.indicator_of_mem hx,Real.norm_of_nonneg (norm_nonneg _)]
    exact hBound x hx
  · rw [Set.indicator_of_notMem hx,norm_zero]
    positivity

theorem tendsto_integral_crossoverReferenceLowerAngularError
    {δ q₀ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q W : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    Tendsto (fun n ↦ ∫ x, crossoverReferenceLowerAngularError (q n) (W n)
      (crossoverRankOneWindingMean (l n+1) m) (crossoverReferenceLowerAngularLimit q₀ τ) x
      ∂crossoverGaussianBlockLaw (l n+1)) atTop (𝓝 0) := by
  have h := tendsto_crossoverRegularAngularLog_fixedWinding hδ hδ₁ h₀ h₀' hτ q W hq hBulk l hl hW hAspect m
  simpa only [crossoverReferenceLowerAngularError,crossoverReferenceLowerAngularLimit,
    crossoverRankOneAngularLogSum,crossoverRankOneScalarReference,crossoverRankOneReferenceIncrement,
    crossoverRankOneWindingMean,crossoverGaussianBlockLaw,ite_true,div_eq_inv_mul] using h

end NHBandPoisson
