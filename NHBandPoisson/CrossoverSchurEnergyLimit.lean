module

public import NHBandPoisson.CrossoverCriticalRankTwoShiftedFubini
public import Mathlib.Topology.MetricSpace.Cauchy

/-! Uniform Schur-energy tails remove the energy cutoff after the
truncated integrals have converged. The truncated limits need no
separate assumption of convergence as the energy bound grows. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_tendsto_crossoverEnergyLimit_of_tail
    (I : ℕ→ℂ) (J : ℕ→ℕ→ℂ) (g : ℕ→ℂ) (e : ℕ→ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hJ : ∀ r,Tendsto (J r) atTop (𝓝 (g r)))
    (hIJ : ∀ r,∀ᶠ n in atTop,dist (I n) (J r n)≤e r) :
    ∃ z : ℂ,Tendsto I atTop (𝓝 z) ∧ Tendsto g atTop (𝓝 z) ∧ ∀ r,dist (g r) z≤e r := by
  have hD (r s : ℕ) : dist (g r) (g s)≤e r+e s := by
    apply le_of_tendsto ((hJ r).dist (hJ s))
    filter_upwards [hIJ r,hIJ s] with n hr hs
    exact (dist_triangle (J r n) (I n) (J s n)).trans (add_le_add
      (by simpa only [dist_comm] using hr) hs)
  have hC : CauchySeq g := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun r hr s hs ↦ (hD r s).trans_lt ?_⟩
    have h := add_lt_add (hN r hr) (hN s hs)
    linarith
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have hg (r : ℕ) : dist (g r) z≤e r := by
    have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hz) (he.const_add (e r))
      (Eventually.of_forall (hD r))
    simpa only [add_zero] using h
  refine ⟨z,?_,hz,hg⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := Filter.Eventually.exists (he.eventually (gt_mem_nhds (by positivity : 0<ε/3)))
  have hE := Metric.tendsto_nhds.mp (hJ r) (ε/3) (by positivity)
  filter_upwards [hIJ r,hE] with n h₁ h₂
  have h := (dist_triangle (I n) (J r n) z).trans
    (add_le_add h₁ (dist_triangle (J r n) (g r) z))
  linarith only [h,h₂,hg r,hr]

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "Y[" l "]" => (Fin (l+1)→G)
local notation "X[" l "]" => (GinibreHermitianComponent 2→RingIncrements (l+1))
local notation "S[" l "]" => (Fin (l+1)→M)
local notation "Ω[" l "]" => (X[l]×S[l]×Y[l])
local notation "T" => (FlagLowerEntry 2→ℂ)
local notation "V[" l "]" => (Fin (l+1)×(F×F)→ℝ)

set_option maxHeartbeats 13000000 in
theorem exists_crossoverCriticalRankTwo_schur_limit_of_energy_cutoffs
    (l W : ℕ→ℕ) (a : ℕ→ℂ) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hτ : 0<τ) (hq₀ : 0≤q₀)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let z n (i : F) := crossoverMicroscopicTestPoint (l n+1:ℝ) (W n:ℝ) (a n) (d i)
    ∃ (b ε : ℝ) (ζ : G→M) (X : ∀ n,Y[l n]→V[l n]) (C : ℝ),
      0<b ∧ 0<ε ∧ 0≤C ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<b → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (x : Y[l n]),
        let s := (finRotate (l n+1)).symm
        let h := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer s h (1-h) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      let ξ n := crossoverRetainedAngularLog b (X n)
      let γ n (y : Y[l n]) i := ginibreHermitianExponential (ξ n y i)
        (isHermitian_crossoverRetainedAngularLog b (X n) y i)
      let v n (y : Y[l n]) := crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n y) (ζ ∘ y) y
      let μ n := crossoverCriticalSchurRadialSectorReference 1 (l n) (W n) (q n) (t n) ε b (v n) univ
      let Φ n (y : Y[l n]) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm
        (W n:ℝ) (q n) (ginibreCyclicCoordinateMatrix (X n y))).im
      let U n (y : Y[l n]) (i : Fin (l n+1)) := ginibreGroupIntervalProduct (γ n y) 0 i.val
      let w n (y : Y[l n]) := compactPhaseCharacter 1 (Φ n y)*
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n:ℝ) (U n y))
      ∀ a₀ : ∀ n,Ω[l n]→G,(∀ n,Measurable (a₀ n)) →
        let Y₀ n (x : Ω[l n]) := ginibreClosedHeightReadout (a₀ n x) (γ n x.2.2)
        let c n := ((l n+1:ℝ)*(W n:ℝ)/Real.pi)^(Fintype.card (FlagLowerEntry 2))
        let A n (x : Ω[l n]×T) := w n x.1.2.2*(c n:ℂ)*
          ginibreCanonicalShiftedSchurIntegrand (a n) (z n) (W n:ℝ) x.1.1 x.1.2.1 (Y₀ n x.1) x.2
        let I n := ∫ x : Ω[l n],w n x.2.2*ginibreCanonicalShiftedSchurIntegral
          (a n) (z n) (W n:ℝ) x.1 x.2.1 (Y₀ n x) ∂μ n
        let J (r : ℕ) n := ∫ x in {x : Ω[l n]×T | (W n:ℝ)*ginibreRingPhysicalSchurCost x.1.1
            (schurFlagUpperOfSpectral (fun i ↦ z n i-a n) x.2)<(r:ℝ)},
          A n x ∂(μ n).prod volume
        ∀ g : ℕ→ℂ, (∀ r,Tendsto (J r) atTop (𝓝 (g r))) →
          ∃ z₀ : ℂ,Tendsto I atTop (𝓝 z₀) ∧ Tendsto g atTop (𝓝 z₀) ∧
            ∀ r,dist (g r) z₀≤C*Real.exp (-(r:ℝ)/4) := by
  intro q t z
  obtain ⟨b,ε,r₀,ζ,X,H,K,hb,hε,hr₀,hH,hK,hζ,hX,hLog,hTr,hF⟩ :=
    exists_crossoverCriticalRankTwo_shifted_schur_fubini l W a d hd hδ hδ' hτ hq₀ hBulk hQ hL hW hWide hRatio
  let C₀ := K^(1/2:ℝ)*H^(1/2:ℝ)
  have hC : C₀≠⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH)
  refine ⟨b,ε,ζ,X,C₀.toReal,hb,hε,ENNReal.toReal_nonneg,hζ,hX,hLog,hTr,?_⟩
  intro ξ γ v μ Φ U w a₀ ha₀ Y₀ c A I J g hJ
  have hAtTop : Tendsto (fun r : ℕ ↦ -(r:ℝ)/4) atTop atBot := by
    have hr : Tendsto (fun r : ℕ ↦ (r:ℝ)/4) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    simpa only [Function.comp_def,neg_div] using tendsto_neg_atTop_atBot.comp hr
  have hTail : Tendsto (fun r : ℕ ↦ C₀.toReal*Real.exp (-(r:ℝ)/4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp hAtTop).const_mul C₀.toReal
  refine exists_tendsto_crossoverEnergyLimit_of_tail I J g _ hTail hJ (fun r ↦ ?_)
  filter_upwards [hF] with n hn
  have h := (hn (a₀ n) (ha₀ n)).2.2.2 (r:ℝ)
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) h
  rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h'
  rw [dist_eq_norm,mul_comm]
  exact h'

end NHBandPoisson
