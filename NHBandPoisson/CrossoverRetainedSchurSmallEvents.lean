module

public import NHBandPoisson.CrossoverRetainedSchurFubini
public import NHBandPoisson.GinibreFrameQuadraticTransferTail

/-! The exterior second moment controls removal of a small-probability
event after the exact complex triangular integral. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→Matrix F F ℂ)
local notation "Y" => (J→ComplexUnitary F)
local notation "T" => (FlagLowerEntry (k+1)→ℂ)

theorem enorm_ginibreCanonicalShiftedSchurIntegral_le_tail_zero
    (a : ℂ) (z : F→ℂ) {W : ℝ} (hW : 0≤W) (x : X) (s : R) (y : Y) :
    ‖ginibreCanonicalShiftedSchurIntegral a z W x s y‖ₑ≤ginibreCanonicalSchurEnergyTail a z W 0 x s y := by
  let c := (l+1:ℝ)*W/Real.pi
  have hc : 0≤c := div_nonneg (mul_nonneg (by positivity) hW) Real.pi_pos.le
  have hAll : {t : T | 0≤W*ginibreRingPhysicalSchurCost x
      (schurFlagUpperOfSpectral (fun i ↦ z i-a) t)}=univ := by
    ext t
    exact iff_true_intro (mul_nonneg hW (ginibreRingPhysicalSchurCost_nonneg x _))
  unfold ginibreCanonicalShiftedSchurIntegral ginibreCanonicalSchurEnergyTail
  dsimp only
  rw [hAll,Measure.restrict_univ,← ofReal_norm,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hc _),ENNReal.ofReal_mul (pow_nonneg hc _),ENNReal.ofReal_pow hc]
  exact mul_le_mul' le_rfl (by simpa only [ofReal_norm] using
    enorm_integral_le_lintegral_enorm (μ:=(volume:Measure T)) (ginibreCanonicalShiftedSchurIntegrand a z W x s y))

set_option maxHeartbeats 850000 in
theorem setLIntegral_ginibreCanonicalShiftedSchurIntegral_le_sqrt_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω) (a : ℂ) (z : F→ℂ)
    {W : ℝ} (hW : 0≤W) (x : Ω→X) (s : Ω→R) (y : Ω→Y)
    (hx : Measurable x) (hs : Measurable s) (hy : Measurable y) :
    (∫⁻ u in A, ‖ginibreCanonicalShiftedSchurIntegral a z W (x u) (s u) (y u)‖ₑ ∂P)≤
      (∫⁻ u, (ginibreCanonicalSchurEnergyTail a z W 0 (x u) (s u) (y u))^2 ∂P)^(1/2:ℝ)*
        (P A)^(1/2:ℝ) := by
  let f (u : Ω) := ginibreCanonicalSchurEnergyTail a z W 0 (x u) (s u) (y u)
  let r : Ω→X×R×Y := fun u ↦ (x u,s u,y u)
  have hr : Measurable r := hx.prodMk (hs.prodMk hy)
  have hm : Measurable f := by
    change Measurable ((fun p : X×R×Y ↦ ginibreCanonicalSchurEnergyTail a z W 0 p.1 p.2.1 p.2.2) ∘ r)
    exact (measurable_ginibreCanonicalSchurEnergyTail (k:=k) (l:=l) a z W 0).comp hr
  have h := ginibreLIntegral_mul_le_sq (P.restrict A) hm.aemeasurable
    (g:=fun _ ↦ (1:ℝ≥0∞)) measurable_const.aemeasurable
  simp only [mul_one,one_pow,lintegral_const,one_mul,Measure.restrict_apply_univ] at h
  refine (lintegral_mono fun u ↦ enorm_ginibreCanonicalShiftedSchurIntegral_le_tail_zero a z hW
    (x u) (s u) (y u)).trans (h.trans ?_)
  exact mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)) le_rfl

set_option maxHeartbeats 3600000 in
theorem ginibreCanonicalShiftedSchurIntegral_weighted_fubini_of_square_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (a : ℂ) (z : F→ℂ)
    {W : ℝ} (hW : 0≤W) (x : Ω→X) (s : Ω→R) (y : Ω→Y) (w : Ω→ℂ)
    (hx : Measurable x) (hs : Measurable s) (hy : Measurable y) (hw : Measurable w)
    {H K : ℝ≥0∞} (hH : H≠⊤) (hK : K≠⊤)
    (hWeight : (∫⁻ u,‖w u‖ₑ^2 ∂P)≤K)
    (hMoment : ∀ r : ℝ, (∫⁻ u,(ginibreCanonicalSchurEnergyTail a z W r (x u) (s u) (y u))^2 ∂P)≤
      ENNReal.ofReal (Real.exp (-r/2))*H) :
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let G (p : Ω×T) := (c:ℂ)*ginibreCanonicalShiftedSchurIntegrand a z W (x p.1) (s p.1) (y p.1) p.2
    let L (u : Ω) := ginibreCanonicalShiftedSchurIntegral a z W (x u) (s u) (y u)
    Integrable (fun p ↦ w p.1*G p) (P.prod volume) ∧ Integrable (fun u ↦ w u*L u) P ∧
    (∫ p,w p.1*G p ∂P.prod volume)=(∫ u,w u*L u ∂P) ∧
    ∀ r : ℝ,
      let A := {p : Ω×T | W*ginibreRingPhysicalSchurCost (x p.1)
        (schurFlagUpperOfSpectral (fun i ↦ z i-a) p.2)<r}
      ENNReal.ofReal ‖(∫ u,w u*L u ∂P)-(∫ p in A,w p.1*G p ∂P.prod volume)‖≤
        ENNReal.ofReal (Real.exp (-r/4))*(K^(1/2:ℝ)*H^(1/2:ℝ)) := by
  intro c G L
  let f (r : ℝ) (u : Ω) := ginibreCanonicalSchurEnergyTail a z W r (x u) (s u) (y u)
  let ψ : Ω→X×R×Y := fun u ↦ (x u,s u,y u)
  have hψ : Measurable ψ := hx.prodMk (hs.prodMk hy)
  have hf (r : ℝ) : Measurable (f r) := by
    change Measurable ((fun p : X×R×Y ↦ ginibreCanonicalSchurEnergyTail a z W r p.1 p.2.1 p.2.2) ∘ ψ)
    exact (measurable_ginibreCanonicalSchurEnergyTail (k:=k) (l:=l) a z W r).comp hψ
  have hBound (r : ℝ) : (∫⁻ u,‖w u‖ₑ*f r u ∂P)≤
      ENNReal.ofReal (Real.exp (-r/4))*(K^(1/2:ℝ)*H^(1/2:ℝ)) := by
    refine (ginibreLIntegral_mul_le_sq P hw.enorm.aemeasurable (hf r).aemeasurable).trans ?_
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hWeight (by norm_num))
      (ENNReal.rpow_le_rpow (hMoment r) (by norm_num))).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ginibreOfReal_exp_rpow_half,
      show (-r/2)/2=-r/4 by ring]
    ac_rfl
  have hFin : (∫⁻ u,‖w u‖ₑ*f 0 u ∂P)<⊤ := (hBound 0).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH))))
  obtain ⟨hI,hL,hEq,hCut⟩ := ginibreCanonicalShiftedSchurIntegral_weighted_fubini_and_truncation
    P a z hW x s y w hx hs hy hw hFin
  exact ⟨hI,hL,hEq,fun r ↦ (hCut r).trans (hBound r)⟩

end NHBandPoisson
