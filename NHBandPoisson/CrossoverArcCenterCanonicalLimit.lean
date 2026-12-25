module

public import NHBandPoisson.CrossoverArcCenterCanonicalMeasurable
public import NHBandPoisson.CrossoverArcWeightedClipComparison

/-! The central pointwise determinant comparison survives reference
integration with a fixed determinant clipping radius. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

theorem measurable_crossoverArcCenterIdealReferenceValue {l : ℕ} {W : ℝ}
    (hW : 0<W) (w : ℂ) (d : ℝ) (m : ℤ) :
    Measurable (fun x : Ω[l] ↦ crossoverArcCenterIdealReferenceValue W w d m x.1 x.2) := by
  let c := crossoverArcCenterCoupling ((l+1:ℝ)/W) w
  have hEq : (fun x : Ω[l] ↦ crossoverArcCenterIdealReferenceValue W w d m x.1 x.2)=
      (fun x : Ω[l] ↦ crossoverArcSampledPathBorder c.1 c.2 d
        (crossoverArcLogAngleFields (crossoverArcCenterReferencePaths W m x)) l) :=
    funext (fun x ↦ crossoverArcCenterIdealReferenceValue_eq_sampled hW w d m x.1 x.2)
  rw [hEq]
  exact ((continuous_crossoverArcSampledPathBorder c.1 c.2 d l).comp
    (continuous_crossoverArcLogAngleFields.comp (continuous_crossoverArcCenterReferencePaths W m))).measurable

set_option maxHeartbeats 5000000 in
/-- The finite determinant approximates the ideal reference determinant on
measurable charts whose complements have arbitrarily small reference mass. -/
theorem eventually_crossoverArcCenterCanonicalReference_sub_ideal_on_good_chart_of_path_limit
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ)
    (a : ∀ n,Fin (l n+1)→ℂ)
    (R : ∀ n,Ω[l n]→Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∃ η>0, ∀ H≥0, ∀ ρ>0, ρ≤η → ∀ᶠ n in atTop, ∀ x,
      crossoverArcCenterReferencePaths (l:=l n) (W n) m x ∈
        crossoverArcReferencePathChart (l n) H ρ → ∀ i,‖R n x i-1‖≤ρ)
    (ν : ∀ n,ProbabilityMeasure Ω[l n]) {ν₀ : ProbabilityMeasure (P×P)}
    (hP : Tendsto (fun n ↦ (ν n).map (crossoverArcCenterReferencePaths (W n) m)) atTop (𝓝 ν₀)) :
    let μ n := (ν n : Measure Ω[l n])
    ∀ η>0, ∀ e>0, ∀ᶠ n in atTop, ∃ S : Set Ω[l n],
      MeasurableSet S ∧ (μ n).real Sᶜ≤η ∧ ∀ x∈S,
        ‖crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x-
          crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2‖≤e := by
  intro μ η hη e he
  let X (n : ℕ) := crossoverArcCenterReferencePaths (l:=l n) (W n) m
  obtain ⟨r₁,hr₁,hR⟩ := hR
  obtain ⟨H,hH,hChart⟩ := exists_crossoverArcReferencePathChart_measure_compl_le hP l hL hη
  let Θ := τ+1
  have hΘ : 0≤Θ := by dsimp only [Θ]; positivity
  obtain ⟨C,r₀,hC,hr₀,hDet⟩ :=
    exists_norm_crossoverArcCenterCanonicalReferenceValue_sub_ideal_le hB hH hΘ w
  let ρ := min r₀ (min r₁ (e/(2*C)))
  have hρ : 0<ρ := lt_min hr₀ (lt_min hr₁ (by positivity))
  have hρ₁ : ρ≤r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₂ : ρ≤e/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
  have hAsp : ∀ᶠ n in atTop,(l n+1:ℝ)≤Θ*W n := by
    filter_upwards [hRatio.eventually (Iio_mem_nhds (lt_add_one τ))] with n hn
    exact (div_le_iff₀ (hW n)).mp hn.le
  have hInv : Tendsto (fun n ↦ (Real.sqrt (W n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)
  filter_upwards [hChart ρ hρ,hR H hH ρ hρ hρ₁,hAsp,hWidth.eventually_ge_atTop 1,
    hInv.eventually (Iio_mem_nhds hρ)] with n hTail hRad hLW hW₁ hI
  let K := crossoverArcReferencePathChart (l n) H ρ
  have hK : MeasurableSet K := (isClosed_crossoverArcReferencePathChart _ _ _).measurableSet
  let S := (X n) ⁻¹' K
  have hX : Measurable (X n) :=
    (continuous_crossoverArcCenterReferencePaths (l:=l n) (W n) m).measurable
  have hS : MeasurableSet S := hK.preimage hX
  have hSmall : (μ n).real Sᶜ≤η := by
    change (μ n).real ((X n) ⁻¹' K)ᶜ≤η
    rw [← preimage_compl,Measure.real,← Measure.map_apply hX hK.compl]
    exact hTail
  refine ⟨S,hS,hSmall,fun x hx ↦ ?_⟩
  have h := hDet (l n) (hl n) hW₁ hLW hρ.le (min_le_left _ _) d m (a n) (R n x)
    (ha n) (hRad x hx) x hx
  have hρe : C*ρ≤e/2 := by
    refine (mul_le_mul_of_nonneg_left hρ₂ hC.le).trans_eq ?_
    field_simp
  exact h.trans (by
    change (Real.sqrt (W n))⁻¹<ρ at hI
    calc
      _ ≤ C*(ρ+ρ) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hI.le) hC.le
      _ ≤ e := by linarith)

theorem eventually_crossoverArcCenterCanonicalReference_sub_ideal_on_good_chart
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ)
    (a : ∀ n,Fin (l n+1)→ℂ)
    (R : ∀ n,Ω[l n]→Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∃ η>0, ∀ H≥0, ∀ ρ>0, ρ≤η → ∀ᶠ n in atTop, ∀ x,
      crossoverArcCenterReferencePaths (l:=l n) (W n) m x ∈
        crossoverArcReferencePathChart (l n) H ρ → ∀ i,‖R n x i-1‖≤ρ) :
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    ∀ η>0, ∀ e>0, ∀ᶠ n in atTop, ∃ S : Set Ω[l n],
      MeasurableSet S ∧ (μ n).real Sᶜ≤η ∧ ∀ x∈S,
        ‖crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x-
          crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2‖≤e := by
  exact eventually_crossoverArcCenterCanonicalReference_sub_ideal_on_good_chart_of_path_limit
    l hl hL W hW hWidth hτ hRatio w d m a R hB ha hR
    (fun n ↦ crossoverArcCenterReferenceLaw (l n) (hW n))
    (tendsto_crossoverArcCenterReferencePathLaw l
      (fun n ↦ (by norm_num : 2≤3).trans (hl n)) hL W hW hWidth hτ hRatio m)

set_option maxHeartbeats 5000000 in
/-- Radial moments can vary with the sampled path. The pointwise comparison
only needs their closeness to one on the retained path chart. -/
theorem tendsto_integral_crossoverArcCenterCanonicalReference_clip_sub_ideal_radialField
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a : ∀ n,Fin (l n+1)→ℂ)
    (R : ∀ n,Ω[l n]→Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∃ η>0, ∀ H≥0, ∀ ρ>0, ρ≤η → ∀ᶠ n in atTop, ∀ x,
      crossoverArcCenterReferencePaths (l:=l n) (W n) m x ∈
        crossoverArcReferencePathChart (l n) H ρ → ∀ i,‖R n x i-1‖≤ρ)
    (hMeas : ∀ n, Measurable (fun x ↦
      crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x)) :
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    Tendsto (fun n ↦ (∫ x,crossoverArcDeterminantClip R₀
        (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x) ∂μ n)-
      (∫ x,crossoverArcDeterminantClip R₀ (crossoverArcCenterIdealReferenceValue
        (W n) w d m x.1 x.2) ∂μ n)) atTop (𝓝 0) := by
  intro μ
  let Ω := fun n ↦ Ω[l n]
  let F (n : ℕ) (x : Ω n) :=
    crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x
  let G (n : ℕ) (x : Ω n) := crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2
  have hFin (n : ℕ) : IsFiniteMeasure (μ n) := by dsimp only [μ]; infer_instance
  have hG (n : ℕ) : AEStronglyMeasurable (G n) (μ n) :=
    (measurable_crossoverArcCenterIdealReferenceValue (hW n) w d m).aestronglyMeasurable
  refine tendsto_integral_crossoverArcDeterminantClip_sub_of_good μ hFin (C:=1) (by norm_num) hR₀
    (fun n ↦ by dsimp only [μ]; rw [probReal_univ]) F G
    (fun n ↦ (hMeas n).aestronglyMeasurable) hG ?_
  exact eventually_crossoverArcCenterCanonicalReference_sub_ideal_on_good_chart
    l hl hL W hW hWidth hτ hRatio w d m a R hB ha hR

set_option maxHeartbeats 4500000 in
theorem tendsto_integral_crossoverArcCenterCanonicalReference_clip_sub_ideal_weighted
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a : ∀ n,Fin (l n+1)→ℂ) (R : ∀ n,Ω[l n]→Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∃ η>0, ∀ H≥0, ∀ ρ>0, ρ≤η → ∀ᶠ n in atTop, ∀ x,
      crossoverArcCenterReferencePaths (l:=l n) (W n) m x ∈
        crossoverArcReferencePathChart (l n) H ρ → ∀ i,‖R n x i-1‖≤ρ)
    (hMeas : ∀ n, Measurable (fun x ↦
      crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x))
    (Q : ∀ n,Ω[l n]→ℂ) {K : ℝ} :
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    (∀ᶠ n in atTop, MemLp (Q n) 2 (μ n) ∧ (∫ x,‖Q n x‖^2 ∂μ n)≤K) →
    Tendsto (fun n ↦ ∫ x,Q n x*(crossoverArcDeterminantClip R₀
        (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x)-
      crossoverArcDeterminantClip R₀ (crossoverArcCenterIdealReferenceValue
        (W n) w d m x.1 x.2)) ∂μ n) atTop (𝓝 0) := by
  intro μ hQ
  have hFin (n : ℕ) : IsFiniteMeasure (μ n) := by dsimp only [μ]; infer_instance
  exact tendsto_crossoverArcWeightedDeterminantClip_sub_of_good μ hFin
    (C:=1) (by norm_num) hR₀ (fun n ↦ by dsimp only [μ]; rw [probReal_univ])
    (fun n x ↦ crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n x) x)
    (fun n x ↦ crossoverArcCenterIdealReferenceValue (W n) w d m x.1 x.2) Q
    (fun n ↦ (hMeas n).aestronglyMeasurable)
    (fun n ↦ (measurable_crossoverArcCenterIdealReferenceValue (hW n) w d m).aestronglyMeasurable)
    (eventually_crossoverArcCenterCanonicalReference_sub_ideal_on_good_chart
      l hl hL W hW hWidth hτ hRatio w d m a R hB ha hR) hQ


theorem tendsto_integral_crossoverArcCenterCanonicalReference_clip_sub_ideal
    (l : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (m : ℤ) {R₀ : ℝ} (hR₀ : 0<R₀)
    (a R : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (hR : ∀ ρ>0, ∀ᶠ n in atTop, ∀ i,‖R n i-1‖≤ρ)
    (hMeas : ∀ n, Measurable (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n)) :=
      fun n ↦ measurable_crossoverArcCenterCanonicalReferenceValue (hl n) (W n) w d m (a n) (R n)) :
    let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
    Tendsto (fun n ↦ (∫ x,crossoverArcDeterminantClip R₀
        (crossoverArcCenterCanonicalReferenceValue (W n) w d m (a n) (R n) x) ∂μ n)-
      (∫ x,crossoverArcDeterminantClip R₀ (crossoverArcCenterIdealReferenceValue
        (W n) w d m x.1 x.2) ∂μ n)) atTop (𝓝 0) := by
  exact tendsto_integral_crossoverArcCenterCanonicalReference_clip_sub_ideal_radialField l hl hL W hW hWidth
    hτ hRatio w d m hR₀ a (fun n _ ↦ R n) hB ha
    ⟨1,one_pos,fun _ _ ρ hρ _ ↦ (hR ρ hρ).mono fun _ hn _ _ i ↦ hn i⟩ hMeas

end NHBandPoisson
