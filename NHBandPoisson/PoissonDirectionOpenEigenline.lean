module

public import NHBandPoisson.PoissonDirectionOpenEigenScore
public import NHBandPoisson.MassEnergyScores
public import NHBandPoisson.OpenLeftPointwiseEigenlineKernel

/-! Both conclusions of Appendix C.1 for the ordinary open right
eigenline under the pointwise counting law. The argument also applies
to the left eigenline by complex conjugation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

/-- Equation (C.1) on the open path, under the right-eigenline kernel
of the ordinary counting measure. Every block has positive mass.
Only the physical endpoints enter the depth in the increment bound. -/
theorem open_right_eigenline_regularity {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ θ∈Ioo (0:ℝ) 1, ∃ c∈Ioc (0:ℝ) 1, ∀ K : ℕ, ∃ C>0,
      ∀ᶠ W : ℕ in atTop, ∀ k n : ℕ, W=k+1 → W≤n+1 → n+1≤W^2 → ∀ z∈bulk δ,
      openRightPointwiseEigenlineKernel k n z {P | ¬(
        (∀ i, 0<markedBlockMass P i ∧
          c≤1-3*‖z‖^2*markedBlockMass P i/openPathMassNeighborhood (markedBlockMass P) i) ∧
        (∀ e : Fin n, |Real.log (markedBlockMass P e.succ)-Real.log (markedBlockMass P e.castSucc)|≤
          C*(columnEta W+θ^pathBondDepth e)))} ≤ ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨d,ε,c,hε,hc,hregular⟩ := exists_openPath_regular_of_small_scores hδ hδ'
  let θ := 14/(14+δ/1000)
  have hθ : 0<θ := by unfold θ; positivity
  have hθ' : θ<1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨θ,⟨hθ,hθ'⟩,min c 1,⟨lt_min hc zero_lt_one,min_le_right _ _⟩,fun K ↦ ?_⟩
  let D := 18+Real.sqrt (44*(K+6:ℕ))
  let C := max (1000/δ*D) (Real.log 20)
  have hD : 0<D := by unfold D; positivity
  have hC : 0<C := (show 0<1000/δ*D by positivity).trans_le (le_max_left _ _)
  have hη : Tendsto columnEta atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (eventually_columnLog.mono fun _ h ↦ columnEta_le_rate h) tendsto_columnDensityRate
  have hsmall := hη.const_mul D
  rw [mul_zero] at hsmall
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop (2*d+3),eventually_columnLog,
    hsmall.eventually_lt_const (lt_min hε (by norm_num : (0:ℝ)<1/4))]
    with W hW hd hl hg k n hk hn hn' z hz
  have hq : ‖z‖^2≤1-δ := hz
  have hz' : ‖z‖≤1 := by nlinarith [norm_nonneg z]
  refine (measure_mono_ae ?_).trans (openRightPointwiseEigenline_score_regularity hW hl hk hn' hz' K)
  filter_upwards [ae_openRightPointwiseEigenlineKernel_blockMass_pos k n z] with P hp hbad
  let y := pathLogMassIncrements (markedBlockMass P)
  let q := fun _ : Fin (n+1) ↦ ‖z‖^2
  let g := D*columnEta W
  by_contra hf
  have hs (e : Fin n) : |openPathEdgeScore q y e|≤g :=
    le_of_not_gt fun he ↦ hf ⟨e,he⟩
  have hr := hregular n (by omega) q y _ (sq_nonneg _) hq
    (fun _ ↦ ⟨sq_nonneg _,hq⟩) (fun _ _ ↦ rfl)
    (fun e ↦ (hs e).trans (hg.le.trans (min_le_left _ _)))
  have hηW : 0≤columnEta W := Real.sqrt_nonneg _
  have hy := openPath_increment_le_of_scores q y hδ (sq_nonneg _) hq
    (fun _ ↦ sq_nonneg _) (fun _ ↦ hq.trans (by linarith)) (fun _ _ ↦ rfl)
    (mul_nonneg hD.le hηW) (hg.le.trans (min_le_right _ _)) hs
  apply hbad
  constructor
  · intro i
    refine ⟨hp i,(min_le_left _ _).trans ((hr.2 i).trans_eq ?_)⟩
    exact openPathVertexMargin_eq_massEnergyMargin q (markedBlockMass P) hp i
  intro e
  refine (hy e).trans (max_le ?_ ?_)
  · rw [← mul_assoc]
    exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity)) hηW hC.le
  exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hηW) (by positivity) hC.le

theorem open_left_eigenline_regularity {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ θ∈Ioo (0:ℝ) 1, ∃ c∈Ioc (0:ℝ) 1, ∀ K : ℕ, ∃ C>0,
      ∀ᶠ W : ℕ in atTop, ∀ k n : ℕ, W=k+1 → W≤n+1 → n+1≤W^2 → ∀ z∈bulk δ,
      openLeftPointwiseEigenlineKernel k n z {P | ¬(
        (∀ i, 0<markedBlockMass P i ∧
          c≤1-3*‖z‖^2*markedBlockMass P i/openPathMassNeighborhood (markedBlockMass P) i) ∧
        (∀ e : Fin n, |Real.log (markedBlockMass P e.succ)-Real.log (markedBlockMass P e.castSucc)|≤
          C*(columnEta W+θ^pathBondDepth e)))} ≤ ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨θ,hθ,c,hc,h⟩ := open_right_eigenline_regularity hδ hδ'
  refine ⟨θ,hθ,c,hc,fun K ↦ ?_⟩
  obtain ⟨C,hC,hK⟩ := h K
  refine ⟨C,hC,?_⟩
  filter_upwards [hK] with W hW k n hk hn hn' z hz
  have he : ‖Complex.conjCLE z‖=‖z‖ := Complex.norm_conj z
  have hz' : Complex.conjCLE z∈bulk δ := by
    change ‖Complex.conjCLE z‖^2≤1-δ
    rw [he]
    exact hz
  rw [openLeftPointwiseEigenlineKernel,Kernel.comap_apply]
  simpa only [he] using hW k n hk hn hn' _ hz'

end NHBandPoisson
