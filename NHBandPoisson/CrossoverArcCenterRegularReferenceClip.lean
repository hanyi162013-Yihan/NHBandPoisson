module

public import NHBandPoisson.CrossoverArcCenterRegularReferenceMoments

/-! Restricting to a fixed regular increment chart preserves the signed
winding limit of each bounded determinant test. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

theorem tendsto_crossoverArcCenterRegularReference_weightedClip_sub
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) {ρ R : ℝ} (hρ : 0<ρ) (hR : 0<R)
    (a : ∀ n,Fin (l n+1)→ℂ) (Q : ∀ n,ℤ→Ω[l n]→ℂ) {K : ℝ} :
    let W (n : ℕ) : ℝ := k n+1
    let hW (n : ℕ) : 0<W n := by positivity
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let T n := 3*((l n+1:ℝ)/W n)/2
    let F n m := crossoverArcCenterRegularReferenceValue ρ (k n) (W n) w d m (a n)
    let G n m := crossoverArcCenterCompanionReferenceValue (k n) (W n) w d m (a n)
    (∀ᶠ n in atTop,∀ m,MemLp (Q n m) 2 (μ n) ∧ (∫ z,‖Q n m z‖^2 ∂μ n)≤K) →
    Tendsto (fun n ↦ (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ z,Q n m z*crossoverArcDeterminantClip R (F n m z) ∂μ n))-
      (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ z,Q n m z*crossoverArcDeterminantClip R (G n m z) ∂μ n))) atTop (𝓝 0) := by
  intro W hW μ T F G hQ
  have hProb (n) : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance
  have hFin (n) : IsFiniteMeasure (μ n) := by unfold μ; infer_instance
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ)))
    (tendsto_natCast_atTop_atTop.comp hk)
  have hF n m : Measurable (F n m) := measurable_crossoverArcCenterRegularReferenceValue (hl n) _ _ _ _ _ _ _
  have hG n m : Measurable (G n m) := measurable_crossoverArcCenterCompanionReferenceValue (hl n) _ _ _ _ _ _
  apply tendsto_crossoverArcWeightedWindingClip_sub μ hProb T (show 0<3*τ/2 by positivity)
    ((hRatio.const_mul 3).div_const 2) hR F G Q (fun n m ↦ (hF n m).aestronglyMeasurable)
    (fun n m ↦ (hG n m).aestronglyMeasurable) hQ
  intro m
  apply tendsto_crossoverArcWeightedDeterminantClip_sub_of_good μ hFin (C:=1) zero_le_one hR
    (fun n ↦ (probReal_univ (μ:=μ n)).le) _ _ _ (fun n ↦ (hF n m).aestronglyMeasurable)
    (fun n ↦ (hG n m).aestronglyMeasurable) _ (hQ.mono fun n hn ↦ hn m)
  intro η hη e he
  filter_upwards [eventually_measureReal_crossoverArcCenterRegularReferenceChart_compl_le l
    (fun n ↦ by have := hl n; omega) hL W hW hWidth hτ hRatio m hρ hη] with n hn
  refine ⟨_,measurableSet_crossoverArcCenterRegularReferenceChart (W n) m ρ,hn,?_⟩
  intro z hz
  simp [F,G,crossoverArcCenterRegularReferenceValue,hz,he.le]

theorem tendsto_crossoverArcCenterRegularReference_clip
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : ℝ) {ρ R : ℝ} (hρ : 0<ρ) (hR : 0<R)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let W (n : ℕ) : ℝ := k n+1
    let hW (n : ℕ) : 0<W n := by positivity
    let T n := 3*((l n+1:ℝ)/W n)/2
    let T₀ := 3*τ/2
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let μ₀ := (crossoverBrownianBridgePathLaw T₀ : Measure P)
    let r := (Real.sqrt T₀:ℂ)*w
    let s := (Real.sqrt T₀:ℂ)*conj w
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ z,crossoverArcDeterminantClip R (crossoverArcCenterRegularReferenceValue ρ
        (k n) (W n) w d m (a n) z) ∂μ n)) atTop
      (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
        ∫ f,crossoverArcDeterminantClip R (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀))) := by
  intro W hW T T₀ μ μ₀ r s
  have hProb (n) : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance
  have hQ : ∀ᶠ n in atTop,∀ _m : ℤ, MemLp (fun _ : Ω[l n] ↦ (1:ℂ)) 2 (μ n) ∧
      (∫ _ : Ω[l n],‖(1:ℂ)‖^2 ∂μ n)≤1 := Eventually.of_forall fun n _ ↦ ⟨memLp_const _,by simp⟩
  have hD := tendsto_crossoverArcCenterRegularReference_weightedClip_sub l k hl hL hk hτ hRatio
    w d hρ hR a (fun _ _ _ ↦ 1) hQ
  have hOld := tendsto_crossoverArcCenterCompanionReference_clip l hl hL k hk hτ hRatio hw d hR a hB ha
  simpa only [one_mul,zero_add,sub_add_cancel] using hD.add hOld

end NHBandPoisson
