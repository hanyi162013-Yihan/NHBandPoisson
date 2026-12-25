module

public import NHBandPoisson.Definition19Angular
public import Mathlib.Analysis.Complex.RealDeriv

/-! The U(k) heat kernel in Definition 1.9 is taken relative to Haar
probability. We compute its semigroup and its generator on translates
of every Weyl character, then give the pinned finite-dimensional laws
and their uniqueness on continuous paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "U" => ComplexUnitary (Fin k)
local notation "H" => complexUnitaryHaar (Fin k)
local notation "W" => GinibreWeylMode k

/-- The spectral heat semigroup acts diagonally on translated characters.
Time zero is included, with transition measure the point mass at I. -/
theorem definition19_heat_character (a : W) (u : U) {t : ℝ} (ht : 0 ≤ t) :
    (∫ v, ginibreWeylModeCharacter a (v⁻¹ * u) ∂(crossoverCompactHeatLaw k t : Measure U)) =
      (Real.exp (-t * ginibreWeylModeEnergy a) : ℂ) * ginibreWeylModeCharacter a u := by
  classical
  rcases ht.eq_or_lt with h | ht
  · subst t
    rw [coe_crossoverCompactHeatLaw_zero, integral_dirac]
    simp
  rw [coe_crossoverCompactHeatLaw_of_pos k ht,
    integral_withDensity_eq_integral_toReal_smul (measurable_ginibreSpectralHeatKernel k t)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let f : C(U, ℂ) := ⟨fun v ↦ ginibreWeylModeCharacter a (v⁻¹ * u),
    (continuous_ginibreWeylModeCharacter a).comp (continuous_inv.mul continuous_const)⟩
  let L : C(U, ℂ) →L[ℂ] ℂ := ginibreUnitaryHaarIntegrate
  have hL : (∫ v, (ginibreSpectralHeatKernel k t v).toReal • f v ∂H) =
      L (ginibreUnitarySpectralHeat k t * f) := by
    change _ = ∫ v, ginibreUnitarySpectralHeat k t v * f v ∂H
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ by
      change (ginibreSpectralHeatKernel k t v).toReal • f v = ginibreUnitarySpectralHeat k t v * f v
      rw [ginibreSpectralHeatKernel, ENNReal.toReal_ofReal (ginibreUnitaryHeatReal_nonneg t ht v),
        Complex.real_smul, ofReal_ginibreUnitaryHeatReal k t ht]
  refine hL.trans ?_
  have hs := (summable_norm_ginibreWeylHeatTerm (k := k) t ht).of_norm
  rw [ginibreUnitarySpectralHeat, ← hs.tsum_mul_right f, L.map_tsum (hs.mul_right f)]
  have hterm (b : W) : L (ginibreWeylHeatTerm t b * f) =
      ginibreWeylHeatCoefficient t b *
      (if b = a then ginibreWeylModeCharacter b u / ginibreWeylModeCharacter b 1 else 0) := by
    change (∫ v, ginibreWeylHeatCoefficient t b * ginibreWeylModeCharacter b v *
      ginibreWeylModeCharacter a (v⁻¹ * u) ∂H) = _
    simp_rw [mul_assoc, integral_const_mul, integral_ginibreWeylModeCharacter_convolution]
  rw [tsum_eq_single a]
  · rw [hterm, ite_eq_left rfl, ginibreWeylModeCharacter_one, ginibreWeylHeatCoefficient,
      Complex.ofReal_mul]
    have hd : (ginibreWeylModeDimension a : ℂ) ≠ 0 := by
      exact_mod_cast (ginibreWeylModeDimension_pos a).ne'
    field_simp
  · intro b hb
    rw [hterm, ite_eq_right hb, mul_zero]

/-- On the unit interval the time parameter is T = 3τ/2. The shifted
squared-frequency difference is the spectral eigenvalue of −Δ. -/
theorem definition19_heat_generator (a : W) (u : U) {τ : ℝ} (hτ : 0 < τ) :
    let T := 3 * τ / 2
    let eig := (∑ i : Fin k, ((a.val i : ℝ) - ((k : ℝ) - 1) / 2)^2) -
      ∑ i : Fin k, ((i.val : ℝ) - ((k : ℝ) - 1) / 2)^2
    HasDerivWithinAt (fun s ↦ ∫ v, ginibreWeylModeCharacter a (v⁻¹ * u)
      ∂(crossoverCompactHeatLaw k (s * T) : Measure U))
      ((-(T / 2) * eig : ℝ) * ginibreWeylModeCharacter a u) (Ici 0) 0 := by
  intro T eig
  let c := -(T / 2) * eig
  have hd : HasDerivAt (fun s ↦ (Real.exp (s * c) : ℂ) * ginibreWeylModeCharacter a u)
      ((c : ℂ) * ginibreWeylModeCharacter a u) 0 := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      ((hasDerivAt_mul_const (x := (0 : ℝ)) c).exp.ofReal_comp.mul_const (ginibreWeylModeCharacter a u))
  refine hd.hasDerivWithinAt.congr_of_mem ?_ (mem_Ici.mpr le_rfl)
  intro s hs
  rw [definition19_heat_character a u (mul_nonneg hs (by unfold T; positivity))]
  have he : ginibreWeylModeEnergy a = eig / 2 := rfl
  rw [he, show -(s * T) * (eig / 2) = s * c by unfold c; ring]

local notation "Path[" n "]" => C(unitInterval, EuclideanSpace ℂ (Fin n × Fin n))

/-- The increments have joint density ∏ p_(sᵢT)(uᵢ) times the terminal
return kernel, divided by p_T(I). The observation at each time is the
ordered product of the preceding increments. -/
theorem definition19_heat_schedule (j m : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (s : Fin (m+1) → ℝ) (hs : ∀ i, 0 < s i) (hsum : (∑ i, s i) < 1) :
    let T := 3 * τ / 2
    let hT : 0 < T := by unfold T; positivity
    let t := crossoverCompactScheduleTime s (fun i ↦ (hs i).le) hsum.le
    let p := ginibreSpectralHeatKernel (j+1)
    let μ := Measure.pi (fun _ : Fin (m+1) ↦ complexUnitaryHaar (Fin (j+1)))
    let D := fun v : Fin (m+1) → ComplexUnitary (Fin (j+1)) ↦
      (p T 1)⁻¹ * ((∏ i, p (s i * T) (v i)) * p ((1 - ∑ i, s i) * T) (ginibreOrderedFinProduct v)⁻¹)
    (∫⁻ v, D v ∂μ) = 1 ∧
      (crossoverCenterCompactBridge j hT : Measure Path[j+1]).map (fun u i ↦ u (t i)) =
        (μ.withDensity D).map (crossoverCompactBlockReadout (j+1) (m+1)) := by
  intro T hT t p μ D
  have he : (∑ i, s i * T) + (1 - ∑ i, s i) * T = T := by
    rw [← Finset.sum_mul]
    ring
  have hD : D = crossoverCompactBridgeScheduleDensity (j+1) (fun i ↦ s i * T) ((1 - ∑ i, s i) * T) := by
    funext v
    unfold crossoverCompactBridgeScheduleDensity
    rw [he]
  rw [hD]
  refine ⟨lintegral_crossoverCompactBridgeScheduleDensity (j+1) m _
    (fun i ↦ mul_pos (hs i) hT) (mul_pos (sub_pos.mpr hsum) hT), ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (crossoverCenterCompactBridge_hasSchedules j hT m s hs hsum)

/-- The probability normalization and the pinned path law at the
paper's time are fixed by the spectral kernel and its interior schedules. -/
theorem definition19_heat_bridge (j : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    let T := 3 * τ / 2
    let hT : 0 < T := by unfold T; positivity
    τ / (2 / 3) = T ∧
    (∫ u, ginibreUnitarySpectralHeat (j+1) T u ∂complexUnitaryHaar (Fin (j+1))) = 1 ∧
    0 < ginibreSpectralHeatKernel (j+1) T 1 ∧
    ∀ B : ProbabilityMeasure Path[j+1], crossoverCompactBridgeHasSchedules (j+1) hT B ↔
      B = crossoverCenterCompactBridge j hT := by
  intro T hT
  refine ⟨by unfold T; ring, integral_ginibreUnitarySpectralHeat T hT,
    ginibreSpectralHeatKernel_one_pos T hT, fun B ↦ ⟨?_, ?_⟩⟩
  · intro hB
    exact eq_of_crossoverCompactBridgeHasSchedules (j+1) hT hB
      (crossoverCenterCompactBridge_hasSchedules j hT)
  · rintro rfl
    exact crossoverCenterCompactBridge_hasSchedules j hT

end NHBandPoisson

