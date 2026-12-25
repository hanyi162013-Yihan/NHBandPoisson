module

public import NHBandPoisson.CrossoverArcCenterCanonicalLimit

/-! The centered canonical reference error vanishes after summing
over the signed winding sectors for every fixed clipping radius. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

set_option maxHeartbeats 4500000 in
/-- The signed reference comparison allows the effective radial moments to depend
on the winding and the sampled path. -/
theorem tendsto_crossoverArcCenterCanonicalReference_clip_radialField
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : ℝ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a : ∀ n,Fin (l n+1)→ℂ)
    (R : ∀ n,ℤ→Ω[l n]→Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∃ η>0, ∀ m, ∀ H≥0, ∀ ρ>0, ρ≤η → ∀ᶠ n in atTop, ∀ x,
      crossoverArcCenterReferencePaths (l:=l n) (W n) m x ∈
        crossoverArcReferencePathChart (l n) H ρ → ∀ i,‖R n m x i-1‖≤ρ)
    (hMeas : ∀ n m, Measurable (fun x ↦
      crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n m x) x)) :
    let T n := 3*((l n+1:ℝ)/W n)/2
    let T₀ := 3*τ/2
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let μ₀ := (crossoverBrownianBridgePathLaw T₀ : Measure P)
    let r := (Real.sqrt T₀:ℂ)*w
    let s := (Real.sqrt T₀:ℂ)*conj w
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ x,crossoverArcDeterminantClip R₀ (crossoverArcCenterCanonicalReferenceValue
        (W n) w d m (a n) (R n m x) x) ∂μ n)) atTop
      (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
        ∫ f,crossoverArcDeterminantClip R₀ (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀))) := by
  intro T T₀ μ μ₀ r s
  obtain ⟨η,hη,hR⟩ := hR
  let F (n : ℕ) (m : ℤ) := ∫ x,crossoverArcDeterminantClip R₀
    (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n m x) x) ∂μ n
  let G (n : ℕ) (m : ℤ) := ∫ x,crossoverArcDeterminantClip R₀
    (crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2) ∂μ n
  let D (n : ℕ) (m : ℤ) := (-1:ℂ)^m*(F n m-G n m)
  let L := ∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
    ∫ f,crossoverArcDeterminantClip R₀ (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀)
  let H (n : ℕ) (m : ℤ) : ℂ := (crossoverGaussianWindingWeight (T n) m:ℂ)*(-1:ℂ)^m
  have hT₀ : 0<T₀ := by dsimp only [T₀]; positivity
  have hTn (n : ℕ) : 0<T n := by dsimp only [T]; positivity [hW n]
  have hT : Tendsto T atTop (𝓝 T₀) := (hRatio.const_mul 3).div_const 2
  have hI (n : ℕ) (U : Ω[l n]→ℂ) :
      ‖∫ x,crossoverArcDeterminantClip R₀ (U x) ∂μ n‖≤R₀ := by
    have hProb : IsProbabilityMeasure (μ n) := by dsimp only [μ]; infer_instance
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ n)
      (Eventually.of_forall (fun x ↦ (norm_crossoverArcDeterminantClip_le hR₀ (U x)).1))
  have hD (m : ℤ) : Tendsto (D · m) atTop (𝓝 0) := by
    have h := tendsto_integral_crossoverArcCenterCanonicalReference_clip_sub_ideal_radialField
      l hl hL W hW hWidth
      hτ hRatio w d m hR₀ a (fun n x ↦ R n m x) hB ha (⟨η,hη,hR m⟩) (fun n ↦ hMeas n m)
    simpa only [D,F,G,mul_zero] using h.const_mul ((-1:ℂ)^m)
  have hDnorm (n : ℕ) (m : ℤ) : ‖D n m‖≤2*R₀ := by
    dsimp only [D]
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hI n _) (hI n _))
  have hDiff := tendsto_crossoverGaussianWindingWeightedSum T hT₀ hT D (fun _ ↦ 0)
    hD (by positivity : 0≤2*R₀) (Eventually.of_forall hDnorm)
  have hH (n : ℕ) (m : ℤ) : ‖H n m‖=crossoverGaussianWindingWeight (T n) m := by
    dsimp only [H]
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,mul_one,Complex.norm_real]
    exact Real.norm_of_nonneg (Real.exp_nonneg _)
  have hS (n : ℕ) (U : ℤ→Ω[l n]→ℂ) :
      Summable (fun m ↦ H n m*∫ x,crossoverArcDeterminantClip R₀ (U m x) ∂μ n) := by
    apply ((summable_crossoverGaussianWindingWeight (hTn n)).mul_right R₀).of_norm_bounded
    intro m
    rw [norm_mul,hH]
    exact mul_le_mul_of_nonneg_left (hI n (U m)) (Real.exp_nonneg _)
  have hSplit (n : ℕ) : (∑' m : ℤ,H n m*F n m)-(∑' m : ℤ,H n m*G n m)=
      ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*D n m := by
    have hF := hS n (fun m x ↦
      crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n m x) x)
    have hG := hS n (fun m x ↦ crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2)
    change Summable (fun m ↦ H n m*F n m) at hF
    change Summable (fun m ↦ H n m*G n m) at hG
    rw [← hF.tsum_sub hG]
    apply tsum_congr
    intro m
    dsimp only [H,D]
    ring
  have hDiff' : Tendsto (fun n ↦ (∑' m : ℤ,H n m*F n m)-(∑' m : ℤ,H n m*G n m)) atTop (𝓝 0) := by
    simp only [mul_zero,tsum_zero] at hDiff
    exact hDiff.congr' (Eventually.of_forall (fun n ↦ (hSplit n).symm))
  have hIdeal : Tendsto (fun n ↦ ∑' m : ℤ,H n m*G n m) atTop (𝓝 L) := by
    have h := tendsto_crossoverArcCenterIdealPhysicalReferenceTests l (fun n ↦ (by norm_num : 2≤3).trans (hl n))
      hL W hW hWidth hτ hRatio hw d (crossoverArcBoundedDeterminantTest R₀ hR₀)
    change Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*
      ((-1:ℂ)^m*G n m)) atTop (𝓝 L) at h
    simpa only [H,mul_assoc] using h
  have h := hDiff'.add hIdeal
  simpa only [sub_add_cancel,zero_add,H,F,L,mul_assoc] using h


theorem tendsto_crossoverArcCenterCanonicalReference_clip
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : ℝ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a R : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∀ ρ>0, ∀ᶠ n in atTop, ∀ i,‖R n i-1‖≤ρ)
    (hMeas : ∀ n m, Measurable (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n)) :=
      fun n m ↦ measurable_crossoverArcCenterCanonicalReferenceValue (hl n) (W n) w d m (a n) (R n)) :
    let T n := 3*((l n+1:ℝ)/W n)/2
    let T₀ := 3*τ/2
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let μ₀ := (crossoverBrownianBridgePathLaw T₀ : Measure P)
    let r := (Real.sqrt T₀:ℂ)*w
    let s := (Real.sqrt T₀:ℂ)*conj w
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ x,crossoverArcDeterminantClip R₀ (crossoverArcCenterCanonicalReferenceValue
        (W n) w d m (a n) (R n) x) ∂μ n)) atTop
      (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
        ∫ f,crossoverArcDeterminantClip R₀ (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀))) := by
  exact tendsto_crossoverArcCenterCanonicalReference_clip_radialField l hl hL W hW hWidth
    hτ hRatio hw d hR₀ a (fun n _ _ ↦ R n) hB ha
    ⟨1,one_pos,fun _ _ _ ρ hρ _ ↦ (hR ρ hρ).mono fun _ hn _ _ i ↦ hn i⟩ hMeas

end NHBandPoisson
