module

public import NHBandPoisson.CrossoverArcCircleHeatRegularity
public import NHBandPoisson.CrossoverDeterminantRootCount

/-! A normalized Palm circle second-moment bound controls the root count
in the inner disk, with the short-arc quadratic constant. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Real
open scoped BigOperators NNReal

namespace NHBandPoisson

def crossoverArcDiskRootCount (δ : ℝ) (p : ℂ[X]) : ℕ := by
  classical
  exact ∑ u ∈ p.roots.toFinset.filter (fun z ↦ ‖z‖≤δ),p.rootMultiplicity u

theorem crossover_exp_crossoverArcDiskRootCount_le (p : ℂ[X]) (c : ℂ) (h₀ : p.eval 0≠0)
    {δ : ℝ} (hδ : 0<δ) :
    Real.exp ((2*Real.log 2)*(crossoverArcDiskRootCount δ p:ℝ))≤
      circleAverage (fun z ↦ ‖crossoverTiltedPolynomial p c z‖^2) 0 (2*δ) := by
  classical
  let S (r : ℝ) := p.roots.toFinset.filter (fun z ↦ ‖z‖≤r)
  let g (u : ℂ) := (p.rootMultiplicity u:ℝ)*Real.log ((2*δ)*‖u‖⁻¹)
  have hp : p≠0 := by rintro rfl; simp at h₀
  have hNonzero (u : ℂ) (hu : u∈S (2*δ)) : u≠0 := by
    have hRoot := Polynomial.mem_roots hp |>.mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
    intro hz
    subst u
    exact h₀ hRoot
  have hSub : S δ⊆S (2*δ) := by
    intro u hu
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨h1,h2.trans (by linarith)⟩
  have hLog (u : ℂ) (hu : u∈S δ) : Real.log 2≤Real.log ((2*δ)*‖u‖⁻¹) := by
    apply Real.log_le_log (by norm_num)
    rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (hNonzero u (hSub hu)))]
    linarith only [(Finset.mem_filter.mp hu).2]
  have hBound : Real.log 2*(crossoverArcDiskRootCount δ p:ℝ)≤∑ u ∈ S (2*δ),g u := by
    calc
      _ = ∑ u ∈ S δ,(p.rootMultiplicity u:ℝ)*Real.log 2 := by
        simp only [crossoverArcDiskRootCount,S,Nat.cast_sum,mul_comm (Real.log 2),Finset.sum_mul]
      _ ≤ ∑ u ∈ S δ,g u := Finset.sum_le_sum (fun u hu ↦
        mul_le_mul_of_nonneg_left (hLog u hu) (Nat.cast_nonneg _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun u hu _ ↦ by
        unfold g
        apply mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg _)
        rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (hNonzero u hu)),one_mul]
        exact (Finset.mem_filter.mp hu).2)
  calc
    _ = Real.exp (2*(Real.log 2*(crossoverArcDiskRootCount δ p:ℝ))) := by rw [mul_assoc]
    _ ≤ Real.exp (2*(∑ u ∈ S (2*δ),g u)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBound (by norm_num))
    _ ≤ _ := crossover_exp_logarithmic_rootCount_le p c h₀ (by positivity)

theorem integral_crossoverArcDiskRootCount_le_shortArcBound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : Ω→ℂ[X]) (c : ℂ) {δ d T : ℝ} (hδ : 0<δ) (hd : 0<d) (hd₁ : d≤1) (hT : 0<T)
    (h₀ : ∀ᵐ ω ∂μ, (p ω).eval 0≠0)
    (hM : AEStronglyMeasurable (fun ω ↦ (crossoverArcDiskRootCount δ (p ω):ℝ)) μ)
    (hI : Integrable (fun ω ↦ circleAverage (fun z ↦ ‖crossoverTiltedPolynomial (p ω) c z‖^2) 0 (2*δ)) μ)
    (hCircle : (∫ ω,circleAverage (fun z ↦ ‖crossoverTiltedPolynomial (p ω) c z‖^2) 0 (2*δ) ∂μ)≤
      crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue (Real.toNNReal T⁻¹))
        T d ((2*δ)^2)/d) :
    (∫ ω,(crossoverArcDiskRootCount δ (p ω):ℝ) ∂μ)≤
      (2*δ^2/Real.log 2)*(d+T*d^2/6) := by
  let g (ω : Ω) := circleAverage (fun z ↦ ‖crossoverTiltedPolynomial (p ω) c z‖^2) 0 (2*δ)
  let f (ω : Ω) := (2*Real.log 2)*(crossoverArcDiskRootCount δ (p ω):ℝ)
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hNonneg : 0≤ᵐ[μ] f := ae_of_all _ (fun ω ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _))
  have hExp : ∀ᵐ ω ∂μ,Real.exp (f ω)≤g ω := by
    filter_upwards [h₀] with ω hω
    exact crossover_exp_crossoverArcDiskRootCount_le (p ω) c hω hδ
  have hJ := crossover_integral_logCount_le_log_integral (hM.const_mul _) hNonneg hI hExp
  have hG : 0<∫ ω,g ω ∂μ := by
    have hOne : ∀ᵐ ω ∂μ,(1:ℝ)≤g ω := by
      filter_upwards [hNonneg,hExp] with ω hω hω'
      exact (Real.one_le_exp_iff.mpr hω).trans hω'
    have h := integral_mono_ae (integrable_const (1:ℝ)) hI hOne
    simpa using zero_lt_one.trans_le (by simpa using h : (1:ℝ)≤∫ ω,g ω ∂μ)
  have ht : 0<(Real.toNNReal T⁻¹ : ℝ≥0) := Real.toNNReal_pos.mpr (by positivity)
  have hLog := crossoverArcShortArcSecondMoment_log_le (continuous_crossoverArcCircleHeatValue ht)
    (crossoverArcCircleHeatValue_nonneg _) (crossoverArcCircleHeatValue_periodic _)
    (integral_crossoverArcCircleHeatValue ht) hd hd₁ hT.le (sq_nonneg (2*δ))
  have hBound := hJ.trans ((Real.log_le_log hG hCircle).trans hLog)
  change (∫ ω,(2*Real.log 2)*(crossoverArcDiskRootCount δ (p ω):ℝ) ∂μ)≤_ at hBound
  rw [integral_const_mul] at hBound
  calc
    _ ≤ ((d+T*d^2/6)*(2*δ)^2)/(2*Real.log 2) :=
      (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr (by rw [mul_comm]; exact hBound)
    _ = _ := by ring

end NHBandPoisson
