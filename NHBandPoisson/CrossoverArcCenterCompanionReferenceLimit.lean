module

public import NHBandPoisson.CrossoverArcCenterCanonicalRadialMeasurable
public import NHBandPoisson.CrossoverArcCenterCanonicalMoment
public import NHBandPoisson.CrossoverArcCenterCompanionRadialSmallness
public import NHBandPoisson.CrossoverArcPhysicalCompanionReadout
public import NHBandPoisson.CrossoverArcWeightedWindingComparison

/-! The clipped scalar reference limit for the actual normalized radial
companion determinant, evaluated at its exact sitewise radial means. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology NNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterCompanionReferenceValue {l : ℕ} (k : ℕ) (W : ℝ)
    (w : ℂ) (d : ℝ) (m : ℤ) (a : Fin (l+1)→ℂ) (x : Ω[l]) : ℂ :=
  let b := x.1.val
  let y (i : Fin (l+1)) :=
    crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  crossoverArcCenteredCompanionReadout b y (fun i ↦ ε*a i) g (ε*w)
    (crossoverArcCenterCompanionRadialReferenceMean k W w d m a x)

theorem crossoverArcCenterCompanionReferenceValue_eq_canonical {l : ℕ}
    (k : ℕ) (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a : Fin (l+1)→ℂ) (x : Ω[l]) :
    crossoverArcCenterCompanionReferenceValue k W w d m a x=
      crossoverArcCenterCanonicalReferenceValue W w d m a
        (crossoverArcCenterCompanionRadialReferenceMean k W w d m a x) x := rfl

theorem measurable_crossoverArcCenterCompanionReferenceValue {l : ℕ} (hl : 3≤l+1)
    (k : ℕ) (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a : Fin (l+1)→ℂ) :
    Measurable (crossoverArcCenterCompanionReferenceValue k W w d m a) :=
  measurable_crossoverArcCenterCanonicalReferenceValue_radialField hl W w d m a _
    (measurable_crossoverArcCenterCompanionRadialReferenceMean k W w d m a)

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverArcCenterCompanionReference_weightedClip_sub_ideal
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (Q : ∀ n,Ω[l n]→ℂ) {K : ℝ} :
    let W (n : ℕ) : ℝ := k n+1
    let hW (n : ℕ) : 0<W n := by positivity
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    (∀ᶠ n in atTop, MemLp (Q n) 2 (μ n) ∧ (∫ x,‖Q n x‖^2 ∂μ n)≤K) →
    Tendsto (fun n ↦ ∫ x,Q n x*(crossoverArcDeterminantClip R₀
        (crossoverArcCenterCompanionReferenceValue (k n) (W n) w d m (a n) x)-
      crossoverArcDeterminantClip R₀ (crossoverArcCenterIdealReferenceValue
        (W n) w d m x.1 x.2)) ∂μ n) atTop (𝓝 0) := by
  intro W hW μ hQ
  have hWidth : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      (tendsto_natCast_atTop_atTop.comp hk)
  have hRad := exists_eventually_crossoverArcCenterCompanionRadialReferenceMean_sub_one_le
    l k hk W hW hWidth w d a hB ha
  obtain ⟨η,hη,hRad⟩ := hRad
  exact tendsto_integral_crossoverArcCenterCanonicalReference_clip_sub_ideal_weighted
    l hl hL W hW hWidth hτ hRatio w d m hR₀ a
    (fun n ↦ crossoverArcCenterCompanionRadialReferenceMean (k n) (W n) w d m (a n))
    hB ha ⟨η,hη,hRad m⟩
    (fun n ↦ measurable_crossoverArcCenterCompanionReferenceValue (hl n) (k n) (W n) w d m (a n))
    Q hQ

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverArcCenterCompanionReference_weightedWindingClip_sub_ideal
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (Q : ∀ n,ℤ→Ω[l n]→ℂ) {K : ℝ} :
    let W (n : ℕ) : ℝ := k n+1
    let hW (n : ℕ) : 0<W n := by positivity
    let T n := 3*((l n+1:ℝ)/W n)/2
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let F n m := crossoverArcCenterCompanionReferenceValue (k n) (W n) w d m (a n)
    let G n m (x : Ω[l n]) := crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2
    (∀ᶠ n in atTop, ∀ m,MemLp (Q n m) 2 (μ n) ∧ (∫ x,‖Q n m x‖^2 ∂μ n)≤K) →
    Tendsto (fun n ↦
      (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
        ∫ x,Q n m x*crossoverArcDeterminantClip R₀ (F n m x) ∂μ n))-
      (∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
        ∫ x,Q n m x*crossoverArcDeterminantClip R₀ (G n m x) ∂μ n))) atTop (𝓝 0) := by
  intro W hW T μ F G hQ
  have hProb (n : ℕ) : IsProbabilityMeasure (μ n) := by dsimp only [μ]; infer_instance
  have hT₀ : 0<3*τ/2 := by positivity
  have hT : Tendsto T atTop (𝓝 (3*τ/2)) := (hRatio.const_mul 3).div_const 2
  exact tendsto_crossoverArcWeightedWindingClip_sub μ hProb T hT₀ hT hR₀ F G Q
    (fun n m ↦ (measurable_crossoverArcCenterCompanionReferenceValue
      (hl n) (k n) (W n) w d m (a n)).aestronglyMeasurable)
    (fun n m ↦ (measurable_crossoverArcCenterIdealReferenceValue (hW n) w d m).aestronglyMeasurable)
    hQ (fun m ↦ tendsto_crossoverArcCenterCompanionReference_weightedClip_sub_ideal
      l hl hL k hk hτ hRatio w d m hR₀ a hB ha (fun n ↦ Q n m) (hQ.mono fun n hn ↦ hn m))

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverArcCenterCompanionReference_clip
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : ℝ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let W (n : ℕ) : ℝ := k n+1
    let hW (n : ℕ) : 0<W n := by positivity
    let T n := 3*((l n+1:ℝ)/(k n+1))/2
    let T₀ := 3*τ/2
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let μ₀ := (crossoverBrownianBridgePathLaw T₀ : Measure P)
    let r := (Real.sqrt T₀:ℂ)*w
    let s := (Real.sqrt T₀:ℂ)*conj w
    Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
      ∫ x,crossoverArcDeterminantClip R₀ (crossoverArcCenterCompanionReferenceValue
        (k n) (W n) w d m (a n) x) ∂μ n)) atTop
      (𝓝 (∑' m : ℤ,(crossoverGaussianWindingWeight T₀ m:ℂ)*((-1:ℂ)^m*
        ∫ f,crossoverArcDeterminantClip R₀ (crossoverArcBridgeResponse r s d m f) ∂μ₀.prod μ₀))) := by
  intro W hW
  have hWidth : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      (tendsto_natCast_atTop_atTop.comp hk)
  exact tendsto_crossoverArcCenterCanonicalReference_clip_radialField l hl hL W hW hWidth
    hτ hRatio hw d hR₀ a (fun n m ↦ crossoverArcCenterCompanionRadialReferenceMean (k n) (W n) w d m (a n))
    hB ha (exists_eventually_crossoverArcCenterCompanionRadialReferenceMean_sub_one_le
      l k hk W hW hWidth w d a hB ha)
    (fun n m ↦ measurable_crossoverArcCenterCompanionReferenceValue (hl n) (k n) (W n) w d m (a n))

set_option maxHeartbeats 3500000 in
theorem tendsto_crossoverArcCenterCompanionReference_moment_of_weightedL2
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) {d : ℝ} (hd : 0≤d) (hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    let W (n : ℕ) : ℝ := k n+1
    let hW (n : ℕ) : 0<W n := by positivity
    let T n := 3*((l n+1:ℝ)/(k n+1))/2
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    let F n m x := crossoverArcCenterCompanionReferenceValue (k n) (W n) w d m (a n) x
    let Q n m := crossoverGaussianWindingWeight (T n) m*(∫ x,‖F n m x‖^2 ∂μ n)
    ∀ {C : ℝ}, 0≤C →
      (∀ᶠ n in atTop, (∀ m, MemLp (F n m) 2 (μ n)) ∧ Summable (Q n) ∧ (∑' m,Q n m)≤C) →
      Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*
        ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ x,F n m x ∂μ n)) atTop
        (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ)) := by
  intro W hW T S μ F Q C hC hMom
  have hWidth : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      (tendsto_natCast_atTop_atTop.comp hk)
  exact tendsto_crossoverArcCenterCanonicalReference_moment_of_weightedL2 l hl hL W hW hWidth
    hτ hRatio hw hd hd₁ a (fun n m ↦ crossoverArcCenterCompanionRadialReferenceMean (k n) (W n) w d m (a n))
    hB ha (exists_eventually_crossoverArcCenterCompanionRadialReferenceMean_sub_one_le
      l k hk W hW hWidth w d a hB ha)
    (fun n m ↦ measurable_crossoverArcCenterCompanionReferenceValue (hl n) (k n) (W n) w d m (a n))
    (C:=C) hC hMom

end NHBandPoisson
