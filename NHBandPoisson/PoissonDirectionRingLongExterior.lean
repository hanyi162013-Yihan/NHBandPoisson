module

public import NHBandPoisson.PoissonDirectionRingLongMoment
public import NHBandPoisson.RowRadialResponse

/-! Both estimates in (C.2) for periodic kernel lines. The variance
of the complex Gaussian action is twice its real component variance. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace NHBandPoisson

open DirectionRing

variable {W n : ℕ}

abbrev probeRingExterior (i : Site W n) := BoxRowExterior (support W n) i → ℂ

abbrev probeRingExteriorLaw (i : Site W n) :=
  Measure.pi (fun _ : BoxRowExterior (support W n) i ↦ entryLaw W)

def probeRingShift (i : Site W n) (z : ℂ) (p : probeRingExterior i) :=
  ‖z‖^2 / (2 * (exteriorRowComponentVariance (support W n) z i p : ℝ))

theorem probeRingShift_eq (hW : 0 < W) (hn : 3 ≤ n) (i : Site W n) (z : ℂ)
    (p : probeRingExterior i) :
    probeRingShift i z p =
      correction i z (pinnedRowCandidate (assembleBoxRowExterior (support W n) i p) z i) := by
  let e := Function.Embedding.subtype (fun j ↦ support W n (i,j))
  let A := assembleBoxRowExterior (support W n) i p
  change ‖z‖^2 / gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) A z i e = _
  rw [gaussianRowSpectralVariance_eq_rowNorm_sq hW,gaussianRowNorm_sq]
  exact congrArg (fun t ↦ ‖z‖^2 / (t / (3*(W:ℝ))))
    (rowSupportMass_eq_neighborhoodMass hW hn i (pinnedRowCandidate A z i))

theorem ringPinned_mean_exterior (i : Site W n) (z : ℂ) {f : BandVector W n → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ A, f (pinnedRowCandidate A z i) ∂matrixLaw W n) =
      ∫⁻ p, f (pinnedRowCandidate (assembleBoxRowExterior (support W n) i p) z i)
        ∂probeRingExteriorLaw i := by
  let P := support W n
  have hF : Measurable (fun A ↦ f (pinnedRowCandidate A z i)) :=
    hf.comp (measurable_pinnedRowCandidate_fixedParameter z i)
  have hg := (continuous_assembleSplitBoxRow P i).measurable
  rw [matrixLaw_eq_map_splitBoxRow W n i,lintegral_map hF hg,
    lintegral_prod (fun a ↦ f (pinnedRowCandidate (assembleSplitBoxRow P i a) z i))
      (hF.comp hg).aemeasurable]
  apply lintegral_congr
  intro p
  simp only [assembleSplitBoxRow,pinnedRowCandidate_addGaussianRow,lintegral_const,
    measure_univ,mul_one]
  rfl

theorem probeRingShift_mean (hW : 0 < W) (hn : 3 ≤ n) (i : Site W n) (z : ℂ) :
    (∫⁻ p, ENNReal.ofReal (probeRingShift i z p) ∂probeRingExteriorLaw i) =
      ∫⁻ A, ENNReal.ofReal (correction i z (pinnedRowCandidate A z i)) ∂matrixLaw W n := by
  have hf : Measurable (fun v ↦ ENNReal.ofReal (correction i z v)) :=
    (measurable_const.div ((continuous_neighbor i.1).measurable.div_const (3*(W:ℝ)))).ennreal_ofReal
  simp_rw [probeRingShift_eq hW hn i z]
  exact (ringPinned_mean_exterior i z hf).symm

/-- The exterior shift in (C.2) is bounded in expectation uniformly
in the pin, length and spectral parameter. -/
theorem direction_ring_shift_exterior {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ b > 0, ∃ C > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, 4 ≤ n → (n:ℝ) ≤ Real.exp (b*W) → ∀ z ∈ bulk δ, ∀ i : Site W n,
      (∫⁻ p, ENNReal.ofReal (probeRingShift i z p) ∂probeRingExteriorLaw i) ≤
        ENNReal.ofReal C := by
  obtain ⟨b,hb,C,hC,a,ha,h⟩ := direction_ring_share_moment hδ hδ'
  refine ⟨b,hb,3/a*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' z hz i
  have hz' : ‖z‖^2 ≤ 1 := (show ‖z‖^2 ≤ 1-δ from hz).trans (sub_le_self _ hδ.le)
  rw [probeRingShift_mean hw (by omega) i z,ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul' le_rfl (hW n hn hn' z hz i))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro A
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (correction_le i hz' A).trans ?_
  have hexp := Real.add_one_le_exp (a*W*probeMatrixShare i z A)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [hexp]

/-- Simultaneous energy tail and exterior mean as in (C.2).
The range includes all rings with at least four blocks that satisfy
the logarithmic length restriction. -/
theorem direction_ring_C2 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∃ C > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, 4 ≤ n → Real.log (2*n) ≤ b*W → ∀ z ∈ bulk δ, ∀ i : Site W n,
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (pinnedRowCandidate X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W)) ∧
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (revisedCoreColumn X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W)) ∧
      (∫⁻ p, ENNReal.ofReal (probeRingShift i z p) ∂probeRingExteriorLaw i) ≤
        ENNReal.ofReal C := by
  obtain ⟨c,hc,u,hu,hm⟩ := direction_ring_max_exponential hδ hδ'
  obtain ⟨v,hv,C,hC,he⟩ := direction_ring_shift_exterior hδ hδ'
  refine ⟨c,hc,min u v,lt_min hu hv,C,hC,?_⟩
  filter_upwards [hm,he] with W hm he n hn hn' z hz i
  have hn₀ : 0 < n := by omega
  have hsize : (n:ℝ) ≤ Real.exp (min u v * W) :=
    (show (n:ℝ) ≤ 2*n by linarith).trans ((Real.log_le_iff_le_exp (by positivity)).mp hn')
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left u v) (Nat.cast_nonneg (α:=ℝ) W)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right u v) (Nat.cast_nonneg (α:=ℝ) W)
  obtain ⟨hA,hB⟩ := hm n hn (hsize.trans (Real.exp_le_exp.mpr h₁)) z hz i
  have htail : ENNReal.ofReal (Real.exp (-u*W)) ≤ ENNReal.ofReal (Real.exp (-min u v*W)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul,neg_mul,Real.exp_le_exp]
    exact neg_le_neg h₁
  exact ⟨hA.trans htail,hB.trans htail,he n hn (hsize.trans (Real.exp_le_exp.mpr h₂)) z hz i⟩

end NHBandPoisson
