module

public import NHBandPoisson.CrossoverArcGaugedGaussianSector
public import NHBandPoisson.CrossoverArcSmallSpatialWeights
public import NHBandPoisson.CrossoverArcPhysicalContinuumMoment

/-! Centered spatial occupation errors vanish in the actual signed
background-companion integral under the finite Gaussian winding law. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

def crossoverArcGaussianSpatialError {l : ℕ} (ρ : ℝ) (k : ℕ) (m : ℤ) (d : unitInterval) (w : ℂ) (a : Fin (l+1)→ℂ) :
    Ω[l]→ℂ := fun x ↦ crossoverArcCutGaussianSpatialWeight ρ k m d w a x-
      (crossoverRankOneRegularChartReference ρ k 0 m).indicator (fun _ ↦ Complex.exp (((d:ℝ)*‖w‖^2:ℝ):ℂ)) x

theorem measurable_crossoverArcGaussianSpatialError {l : ℕ} (hl : 3≤l+1) (ρ : ℝ) (k : ℕ) (m : ℤ)
    (d : unitInterval) (w : ℂ) (a : Fin (l+1)→ℂ) : Measurable (crossoverArcGaussianSpatialError ρ k m d w a) :=
  ((measurable_crossoverArcCenterSpatialWeight hl ρ k m _ _ _ _).comp (continuous_crossoverArcGaussianCompanionCoordinates _).measurable).sub
    (measurable_const.indicator (measurableSet_crossoverRankOneRegularChartReference _ _ _ _))

theorem exists_crossoverArcGaussianSpatialError_bounds
    {τ : ℝ} (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop) (hLen : ∀ n,3≤l n+1)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (ha : ∀ n i,‖a n i‖≤B) :
    ∃ r>0, ∀ ρ∈Ioc 0 r,
      let ν n := crossoverGaussianBlockLaw (l n+1)
      let Z n m := crossoverArcGaussianSpatialError ρ (k n) m d w (a n)
      (∀ᶠ n in atTop,∀ m x,‖Z n m x‖≤1) ∧
      ∀ m,∀ η>0,∀ e>0,∀ᶠ n in atTop,∃ S : Set Ω[l n],MeasurableSet S ∧ (ν n |>.prod (ν n)).real Sᶜ≤η ∧ ∀ x∈S,‖Z n m x‖≤e := by
  let W (n : ℕ) : ℝ := k n+1
  let L (n : ℕ) : ℝ := l n+1
  let ε (n : ℕ) : ℂ := ((Real.sqrt (L n*W n))⁻¹:ℝ)
  let A n := crossoverArcDiscreteInterval (l n) d
  have hW n : 0<W n := by unfold W; positivity
  have hL n : 0<L n := by unfold L; positivity
  have hctrl : ∀ᶠ n in atTop, 3≤l n+1 ∧ (l n+1:ℝ)≤(τ+1)*(k n+1:ℝ) ∧
      (k n+1:ℝ)*(l n+1:ℝ)*‖ε n‖^2=1 ∧ ∀ i,‖a n i‖≤B := by
    filter_upwards [hRatio.eventually_le_const (lt_add_one τ)] with n hn
    refine ⟨hLen n,(div_le_iff₀ (hW n)).mp hn,?_,ha n⟩
    change W n*L n*‖(↑((Real.sqrt (L n*W n))⁻¹):ℂ)‖^2=1
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt (by positivity)]
    field_simp [(hL n).ne',(hW n).ne']
  have H e (he : 0<e) := exists_eventually_norm_crossoverArcGaugedSpatialMultiplier_sub_le l k hk
    (τ+1) A a ε w (tendsto_card_crossoverArcDiscreteInterval_div l hl d) hctrl he
  obtain ⟨s,hs,Hs⟩ := H 1 zero_lt_one
  refine ⟨s,hs,?_⟩
  intro ρ hρ ν Z
  let S n m r := crossoverRankOneRegularChartReference (l:=l n) r (k n) 0 m
  let b n (x : Ω[l n]) := crossoverRankOneScalarReference 0 (W n) x.1
  let y n (m : ℤ) (x : Ω[l n]) (i : Fin (l n+1)) := crossoverRankOneScalarReference 0 (W n) x.2 i+crossoverRankOneWindingMean (l n+1) m
  let E := Complex.exp (((d:ℝ)*‖w‖^2:ℝ):ℂ)
  have hMem n m x r : x∈S n m r ↔ ∀ i,|b n x i|+|y n m x i|≤r := by
    simp only [S,crossoverRankOneRegularChartReference,norm_zero,zero_pow (by decide : (2:ℕ)≠0),W,b,y,Nat.cast_add_one,mem_ofPred_eq]
  have hZ n m x : Z n m x=(S n m ρ).indicator
      (fun u ↦ crossoverArcGaugedSpatialMultiplier (k n) (A n) (a n) (ε n) w (b n u) (y n m u)-E) x := by
    have he : crossoverArcGaussianCompanionCoordinates (W n) x∈crossoverArcCenterRegularReferenceChart (W n) m ρ ↔ x∈S n m ρ :=
      (hMem n m x ρ).symm
    simp only [Z,crossoverArcGaussianSpatialError,crossoverArcCutGaussianSpatialWeight,crossoverArcCenterSpatialWeight]
    by_cases h : x∈S n m ρ
    · rw [indicator_of_mem (he.mpr h),indicator_of_mem h,indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (mt he.mp h),indicator_of_notMem h,indicator_of_notMem h,sub_zero]
  have hstep n m x r R (h : x∈S n m r) (hr : r≤R) i : |b n x i|≤R ∧ |y n m x i|≤R := by
    have ht := ((hMem n m x r).mp h i).trans hr
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans ht,(le_add_of_nonneg_left (abs_nonneg _)).trans ht⟩
  constructor
  · filter_upwards [Hs] with n hn m x
    rw [hZ]
    by_cases h : x∈S n m ρ
    · rw [indicator_of_mem h]
      exact hn _ _ (sum_crossoverRankOneScalarReference _ _ _) (hstep n m x ρ s h hρ.2)
    · rw [indicator_of_notMem h,norm_zero]; exact zero_le_one
  · intro m η hη e he
    obtain ⟨r,hr,Hr⟩ := H e he
    let t := min r ρ
    have ht : 0<t := lt_min hr hρ.1
    have hcut := tendsto_measureReal_crossoverRankOneRegularChartReference_compl (δ:=1) zero_lt_one le_rfl ht
      (fun _ ↦ (0:ℂ)) (Eventually.of_forall (fun _ ↦ by norm_num)) l k hl hk (by simpa using hRatio) m
    filter_upwards [Hr,hcut.eventually_le_const hη] with n hn hprob
    refine ⟨S n m t,measurableSet_crossoverRankOneRegularChartReference _ _ _ _,hprob,?_⟩
    intro x hx
    have hxρ : x∈S n m ρ := (hMem n m x ρ).mpr (fun i ↦ ((hMem n m x t).mp hx i).trans (min_le_right _ _))
    rw [hZ,indicator_of_mem hxρ]
    exact hn _ _ (sum_crossoverRankOneScalarReference _ _ _) (hstep n m x t r hx (min_le_left _ _))

end NHBandPoisson
