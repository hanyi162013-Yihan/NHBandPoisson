module

public import NHBandPoisson.RingWindowFiniteCircleMean
public import NHBandPoisson.CriticalRingPhysicalMassIncrementLower
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The geometric interpolant has expected mass at most one inside
each cell. A positive adjacent mean-square increment makes the
inequality strict at every interior time of every cell. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem exp_weighted_log_le_arithmetic {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (θ : unitInterval) :
    Real.exp ((1-(θ:ℝ))*Real.log x+(θ:ℝ)*Real.log y) ≤ (1-(θ:ℝ))*x+(θ:ℝ)*y := by
  have h := convexOn_exp.2 (mem_univ (Real.log x)) (mem_univ (Real.log y))
    (sub_nonneg.mpr θ.2.2) θ.2.1 (by ring : (1-(θ:ℝ))+(θ:ℝ) = 1)
  simpa only [smul_eq_mul,Real.exp_log hx,Real.exp_log hy] using h

theorem exp_weighted_log_lt_arithmetic {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (θ : unitInterval) (hθ₀ : 0 < (θ:ℝ)) (hθ₁ : (θ:ℝ) < 1) :
    Real.exp ((1-(θ:ℝ))*Real.log x+(θ:ℝ)*Real.log y) < (1-(θ:ℝ))*x+(θ:ℝ)*y := by
  have hNe : Real.log x ≠ Real.log y := by
    intro h
    apply hxy
    rw [← Real.exp_log hx,← Real.exp_log hy,h]
  have h := strictConvexOn_exp.2 (mem_univ (Real.log x)) (mem_univ (Real.log y)) hNe
    (sub_pos.mpr hθ₁) hθ₀ (by ring : (1-(θ:ℝ))+(θ:ℝ) = 1)
  simpa only [smul_eq_mul,Real.exp_log hx,Real.exp_log hy] using h

theorem integral_ringWindowFiniteCircleMass_cell_mean
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (j : Fin (k+1)) (θ : unitInterval) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    let F (f : Profile) := f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle)
    (∫ f, F f ∂μ) ≤ 1 ∧ (0 < (θ:ℝ) → (θ:ℝ) < 1 →
      0 < (∫ f, (f (blockCoordinate (j+1):UnitAddCircle)-f (blockCoordinate j:UnitAddCircle))^2 ∂μ) →
        (∫ f, F f ∂μ) < 1) := by
  intro μ F
  let X (f : Profile) := f (blockCoordinate j:UnitAddCircle)
  let Y (f : Profile) := f (blockCoordinate (j+1):UnitAddCircle)
  let T (f : Profile) := (1-(θ:ℝ))*X f+(θ:ℝ)*Y f
  let D (f : Profile) := T f-F f
  have hX : Integrable X μ := integrable_ringWindowFiniteCircleMass_site k left U j
  have hY : Integrable Y μ := integrable_ringWindowFiniteCircleMass_site k left U (j+1)
  have hI : Integrable T μ := (hX.const_mul _).add (hY.const_mul _)
  have hF : Continuous F := continuous_eval_const _
  have hK : ∀ᵐ f ∂μ, 0 < X f ∧ 0 < Y f ∧
      F f = Real.exp ((1-(θ:ℝ))*Real.log (X f)+(θ:ℝ)*Real.log (Y f)) := by
    filter_upwards [ae_ringWindowFiniteCircleMass_site_pos (W := m+2) k left U j,
      ae_ringWindowFiniteCircleMass_site_pos (W := m+2) k left U (j+1),
      ae_ringWindowCircleMass_geometricCell (W := m+2) k ((by decide : 2 ≤ 4).trans hk) left U j θ]
        with f hx hy hGeo
    exact ⟨hx,hy,hGeo⟩
  have hB : ∀ᵐ f ∂μ, 0 ≤ F f ∧ F f ≤ T f := by
    filter_upwards [hK] with f hf
    rw [hf.2.2]
    exact ⟨Real.exp_nonneg _,exp_weighted_log_le_arithmetic hf.1 hf.2.1 θ⟩
  have hFI : Integrable F μ := hI.mono' hF.measurable.aestronglyMeasurable (hB.mono fun f hf ↦ by
    rw [Real.norm_of_nonneg hf.1]
    exact hf.2)
  have hMean : (∫ f, T f ∂μ) = 1 := by
    have hA : (∫ f, X f ∂μ) = 1 := integral_ringWindowFiniteCircleMass_site_eq_one m k hk left hU hBulk hCount j
    have hB : (∫ f, Y f ∂μ) = 1 := integral_ringWindowFiniteCircleMass_site_eq_one m k hk left hU hBulk hCount (j+1)
    change (∫ f, (1-(θ:ℝ))*X f+(θ:ℝ)*Y f ∂μ) = 1
    rw [integral_add (hX.const_mul _) (hY.const_mul _),integral_const_mul,integral_const_mul,hA,hB]
    ring
  have hLe : (∫ f, F f ∂μ) ≤ 1 :=
    (integral_mono_ae hFI hI (hB.mono fun _ h ↦ h.2)).trans_eq hMean
  refine ⟨hLe,fun hθ₀ hθ₁ hVar ↦ ?_⟩
  by_contra! hGe
  have hEq : (∫ f, F f ∂μ) = 1 := hLe.antisymm hGe
  have hZero : (∫ f, D f ∂μ) = 0 := by
    change (∫ f, T f-F f ∂μ) = 0
    rw [integral_sub hI hFI,hMean,hEq,sub_self]
  have hD := (integral_eq_zero_iff_of_nonneg_ae (hB.mono fun _ h ↦ sub_nonneg.mpr h.2) (hI.sub hFI)).mp hZero
  have hAe : ∀ᵐ f ∂μ, (Y f-X f)^2 = 0 := by
    filter_upwards [hD,hK] with f hf hg
    by_cases he : X f = Y f
    · rw [he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    have h := exp_weighted_log_lt_arithmetic hg.1 hg.2.1 he θ hθ₀ hθ₁
    rw [← hg.2.2] at h
    change T f-F f = 0 at hf
    change F f < T f at h
    exfalso
    linarith only [hf,h]
  have hV := integral_eq_zero_of_ae hAe
  change 0 < (∫ f, (Y f-X f)^2 ∂μ) at hVar
  rw [hV] at hVar
  exact lt_irrefl 0 hVar

theorem integral_ringWindowFiniteCircleMass_adjacentPair_eq_physical
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (j : Fin (k+1))
    {G : ℝ × ℝ → ℝ} (hG : Measurable G) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    let ν := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
    (∫ f, G (f (blockCoordinate j:UnitAddCircle),f (blockCoordinate (j+1):UnitAddCircle)) ∂μ) =
      ∫ x, G (x 0,x 1) ∂ν := by
  intro μ ν
  let L := k+1
  let T := circleMassTranslate (blockCoordinate j:UnitAddCircle)
  let D (f : Profile) := G (f (blockCoordinate (0:Fin L):UnitAddCircle),
    f (blockCoordinate (1:Fin L):UnitAddCircle))
  let E (f : Profile) (i : Fin L) := f (blockCoordinate i:UnitAddCircle)
  let A (x : Fin L → ℝ) := G (x 0,x 1)
  have hD : Measurable D := hG.comp ((continuous_eval_const _).measurable.prodMk
    (continuous_eval_const _).measurable)
  have hA : Measurable A := hG.comp ((measurable_pi_apply (0:Fin L)).prodMk (measurable_pi_apply (1:Fin L)))
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hT : Measurable T := (continuous_circleMassTranslate (blockCoordinate j:UnitAddCircle)).measurable
  have hPres : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure
    (ringWindowFiniteCircleMassLaw_map_translate m k hk left hU hBulk hCount j)
  have hRead (f : Profile) : D (T f) =
      G (f (blockCoordinate j:UnitAddCircle),f (blockCoordinate (j+1):UnitAddCircle)) := by
    change G (f ((blockCoordinate (0:Fin L):UnitAddCircle)+(blockCoordinate j:UnitAddCircle)),
      f ((blockCoordinate (1:Fin L):UnitAddCircle)+(blockCoordinate j:UnitAddCircle))) = _
    rw [← coe_blockCoordinate_add,← coe_blockCoordinate_add,zero_add,add_comm (1:Fin L) j]
  have hGrid : μ.map E = ν := by
    have h := congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hCount (id : Fin L → Fin L))
    change ((ringWindowScaledMassProbability (W := m+2) k left U : Measure C(unitInterval, ℝ)).map
      (E ∘ ringPeriodicPath)) = ν.map id at h
    change (((ringWindowScaledMassProbability (W := m+2) k left U : Measure C(unitInterval, ℝ)).map
      ringPeriodicPath).map E) = ν
    rw [Measure.map_map hE continuous_ringPeriodicPath.measurable,h,Measure.map_id]
  simp_rw [← hRead]
  rw [← integral_map hT.aemeasurable hD.aestronglyMeasurable,hPres]
  change (∫ f, A (E f) ∂μ) = ∫ x, A x ∂ν
  rw [← integral_map hE.aemeasurable hA.aestronglyMeasurable,hGrid]

theorem integral_ringWindowFiniteCircleMass_adjacentSq_eq_physical
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (j : Fin (k+1)) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    let ν := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
    (∫ f, (f (blockCoordinate (j+1):UnitAddCircle)-f (blockCoordinate j:UnitAddCircle))^2 ∂μ) =
      ∫ x, (x 1-x 0)^2 ∂ν :=
  integral_ringWindowFiniteCircleMass_adjacentPair_eq_physical m k hk left hU hBulk hCount j
    (G := fun x : ℝ × ℝ ↦ (x.2-x.1)^2)
    ((continuous_snd.sub continuous_fst).fun_pow 2).measurable

theorem eventually_integral_ringWindowFiniteCircleMass_cell_lt_one_of_critical_ratio
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) :
    ∀ᶠ n in atTop, ∀ left : Bool, ∀ (j : Fin (k n+1)) (θ : unitInterval),
      0 < (θ:ℝ) → (θ:ℝ) < 1 →
      let μ := ((ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)).map ringPeriodicPath :
        Measure Profile)
      (∫ f, f ((unitIntervalRingCellTime j θ:ℝ):UnitAddCircle) ∂μ) < 1 := by
  have hLo := (hRatio.eventually (Ioi_mem_nhds (by linarith only [hρ] : ρ/2 < ρ))).mono fun _ h ↦ h.le
  have hHi := (hRatio.eventually (Iio_mem_nhds (by linarith : ρ < ρ+1))).mono fun _ h ↦ h.le
  obtain ⟨C,hC,hInc⟩ := exists_eventually_integral_physicalRingMassIncrementSq_ge
    m k hk hWidth (by positivity : 0 < ρ/2) (by positivity : 0 < ρ+1) hLo hHi r hr hr' hRadius U hU hSub hCount
  filter_upwards [hInc,hCount] with n hn hCount' left j θ hθ₀ hθ₁ μ
  let L := k n+1
  have hBulk : ∀ z ∈ U n, ‖z‖ ≤ 1 := fun z hz ↦ (hSub n z hz).trans (hr' n)
  have hL : 4 ≤ L := hk n
  have hL' : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hOne : 0 < (1:Fin L).val := by
    simp [Nat.mod_eq_of_lt (show 1 < L by omega)]
  have hHalf : blockCoordinate (1:Fin L) ≤ 1/2 := by
    rw [blockCoordinate_one_eq_inv (by omega : 2 ≤ L)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hL'])
  have hInc' := hn left (1:Fin L) hOne hHalf
  have hPos : 0 < blockCoordinate (1:Fin L) :=
    div_pos (Nat.cast_pos.mpr hOne) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hVar := (mul_pos hC hPos).trans_le hInc'
  have hCell := integral_ringWindowFiniteCircleMass_cell_mean (m n) (k n) (hk n) left (hU n) hBulk hCount' j θ
  apply hCell.2 hθ₀ hθ₁
  rw [integral_ringWindowFiniteCircleMass_adjacentSq_eq_physical (m n) (k n) (hk n) left (hU n) hBulk hCount' j]
  exact hVar

end NHBandPoisson
