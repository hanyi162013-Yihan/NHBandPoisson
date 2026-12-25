module

public import NHBandPoisson.GinibreHeatProbability
public import NHBandPoisson.GinibreHeatSymmetry
public import NHBandPoisson.GinibreHeatPeakBounds
public import NHBandPoisson.GinibreBridgeCyclicWindow

/-! The all-rank spectral heat kernel defines probability step and bridge
laws. The heat peak controls every cyclic window of length at most two
thirds of the bridge when its total time is sufficiently small. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

def ginibreSpectralHeatKernel (k : ℕ) (t : ℝ) (u : ComplexUnitary (Fin k)) : ℝ≥0∞ :=
  ENNReal.ofReal (ginibreUnitaryHeatReal k t u)

theorem measurable_ginibreSpectralHeatKernel (k : ℕ) (t : ℝ) :
    Measurable (ginibreSpectralHeatKernel k t) :=
  (continuous_ginibreUnitaryHeatReal k t).measurable.ennreal_ofReal

theorem ginibreSpectralHeatKernel_ne_top (k : ℕ) (t : ℝ) (u : ComplexUnitary (Fin k)) :
    ginibreSpectralHeatKernel k t u≠⊤ := ENNReal.ofReal_ne_top

theorem ginibreSpectralHeatKernel_inv (t : ℝ) (ht : 0<t) (u : U[k]) :
    ginibreSpectralHeatKernel k t u⁻¹=ginibreSpectralHeatKernel k t u := by
  unfold ginibreSpectralHeatKernel ginibreUnitaryHeatReal
  rw [ginibreUnitarySpectralHeat_inv t ht]

theorem ginibreSpectralHeatKernel_one (t : ℝ) (ht : 0<t) :
    ginibreSpectralHeatKernel k t (1:U[k])=ENNReal.ofReal (ginibreUnitarySpectralHeatPeak k t) := by
  unfold ginibreSpectralHeatKernel ginibreUnitaryHeatReal
  rw [ginibreUnitarySpectralHeat_one t ht,Complex.ofReal_re]

theorem ginibreSpectralHeatKernel_one_pos (t : ℝ) (ht : 0<t) :
    0<ginibreSpectralHeatKernel k t (1:U[k]) := by
  rw [ginibreSpectralHeatKernel_one t ht]
  exact ENNReal.ofReal_pos.mpr (ginibreUnitarySpectralHeatPeak_pos k t ht)

theorem ginibreKernelConvolutionSemigroup_spectralHeat (k : ℕ) :
    ginibreKernelConvolutionSemigroup H[k] (ginibreSpectralHeatKernel k) := by
  intro s t hs ht u
  let p := ginibreUnitaryHeatReal k s
  let q := ginibreUnitaryHeatReal k t
  let f (v : U[k]) := p v*q (v⁻¹*u)
  have hf : Continuous f := (continuous_ginibreUnitaryHeatReal k s).mul
    ((continuous_ginibreUnitaryHeatReal k t).comp (continuous_inv.mul continuous_const))
  have hn (v : U[k]) : 0≤f v :=
    mul_nonneg (ginibreUnitaryHeatReal_nonneg s hs v) (ginibreUnitaryHeatReal_nonneg t ht (v⁻¹*u))
  have hi : Integrable f H[k] := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq : (∫ v : U[k], f v ∂H[k])=ginibreUnitaryHeatReal k (s+t) u := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,ofReal_ginibreUnitaryHeatReal k _ (add_pos hs ht)]
    simp_rw [f,p,q,Complex.ofReal_mul,
      ofReal_ginibreUnitaryHeatReal k s hs,ofReal_ginibreUnitaryHeatReal k t ht]
    exact integral_ginibreUnitarySpectralHeat_convolution s t hs ht u
  have hP (v : U[k]) : ginibreSpectralHeatKernel k s v*ginibreSpectralHeatKernel k t (v⁻¹*u) =
      ENNReal.ofReal (f v) := by
    exact (ENNReal.ofReal_mul (ginibreUnitaryHeatReal_nonneg s hs v)).symm
  simp_rw [hP]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),hEq]
  rfl

theorem isProbabilityMeasure_ginibreSpectralHeatStep (k : ℕ) (t : ℝ) (ht : 0<t) :
    IsProbabilityMeasure ((H[k]).withDensity (ginibreSpectralHeatKernel k t)) := by
  constructor
  have hi : Integrable (ginibreUnitaryHeatReal k t) H[k] :=
    (continuous_ginibreUnitaryHeatReal k t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold ginibreSpectralHeatKernel
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (ginibreUnitaryHeatReal_nonneg t ht)),
    integral_ginibreUnitaryHeatReal k t ht,ENNReal.ofReal_one]

def ginibreSpectralHeatBridge (k : ℕ) (τ : ℝ) (n : ℕ) :
    Measure (Fin (n+1) → ComplexUnitary (Fin k)) :=
  ginibreNormalizedClosedBridge H[k] (ginibreSpectralHeatKernel k) τ n

theorem isProbabilityMeasure_ginibreSpectralHeatBridge (k : ℕ) {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    IsProbabilityMeasure (ginibreSpectralHeatBridge k τ n) := by
  have ht : 0<(n+1:ℝ)*τ := by positivity
  exact isProbabilityMeasure_ginibreNormalizedClosedBridge H[k] (ginibreSpectralHeatKernel k)
    (measurable_ginibreSpectralHeatKernel k) (ginibreKernelConvolutionSemigroup_spectralHeat k) hτ n
    (ginibreSpectralHeatKernel_one_pos _ ht).ne' (ginibreSpectralHeatKernel_ne_top _ _ _)

theorem exists_ginibreSpectralHeatBridge_window_bound (rank : ℕ) :
    ∃ t₀ B : ℝ, 0<t₀ ∧ 0<B ∧
      ∀ (τ : ℝ), 0<τ → ∀ (m n : ℕ), ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) →
      (((m+n:ℕ)+1:ℝ)*τ)≤t₀ →
      ∀ (s : Fin (m+n+1)) (g : (Fin m → ComplexUnitary (Fin rank)) → ℝ≥0∞),
      Measurable g →
      let η := (complexUnitaryHaar (Fin rank)).withDensity (ginibreSpectralHeatKernel rank τ)
      let e := ginibreCyclicWindowIndex (show m≤m+n+1 by omega) s
      (∫⁻ x, g (x ∘ e) ∂ginibreSpectralHeatBridge rank τ (m+n)) ≤
        ENNReal.ofReal B * ∫⁻ x, g x ∂Measure.pi (fun _ : Fin m ↦ η) := by
  obtain ⟨T,c,C,hT,hc,hC,hPk⟩ := exists_ginibreUnitarySpectralHeatPeak_short_time rank
  let q := (rank:ℝ)^2/2
  refine ⟨T,(C/c)*3^q,hT,by positivity,fun τ hτ m n hmn hSmall s g hg ↦ ?_⟩
  let r := (n+1:ℝ)*τ
  let t := ((m+n:ℕ)+1:ℝ)*τ
  have hr : 0<r := by dsimp [r]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hrt : r≤t := by
    apply mul_le_mul_of_nonneg_right _ hτ.le
    have hn : (n:ℝ)≤(m+n:ℕ) := by exact_mod_cast Nat.le_add_left n m
    exact add_le_add_left hn 1
  have hOne (a : ℝ) (ha : 0<a) : (ginibreSpectralHeatKernel rank a
      (1:ComplexUnitary (Fin rank))).toReal=ginibreUnitarySpectralHeatPeak rank a := by
    rw [ginibreSpectralHeatKernel_one a ha,
      ENNReal.toReal_ofReal (ginibreUnitarySpectralHeatPeak_pos rank a ha).le]
  unfold ginibreSpectralHeatBridge
  apply lintegral_ginibreNormalizedUnitaryBridge_window_le_of_peak rank (ginibreSpectralHeatKernel rank)
    (measurable_ginibreSpectralHeatKernel rank) (ginibreKernelConvolutionSemigroup_spectralHeat rank)
    ginibreSpectralHeatKernel_inv (fun a _ u ↦ ginibreSpectralHeatKernel_ne_top rank a u)
    hτ (show 0≤q by dsimp [q]; positivity) hc hC.le m n hmn _ _ s g hg
  · rw [hOne r hr]
    exact (hPk r hr (hrt.trans hSmall)).2
  · rw [hOne t ht]
    exact (hPk t ht hSmall).1

end NHBandPoisson
