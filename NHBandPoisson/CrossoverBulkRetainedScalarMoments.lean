module

public import NHBandPoisson.CrossoverBulkScalarChartEnvelope
public import NHBandPoisson.CrossoverBulkScalarTiltProduct
public import NHBandPoisson.CrossoverBulkPositiveClippedExponentialEnergy
public import NHBandPoisson.CrossoverBulkRadialExponentialEnergy
public import NHBandPoisson.CrossoverBulkHeatChartEnergy
public import NHBandPoisson.CrossoverBulkNormalizedScalarMeasurable

/-! Exponential moment budget for the tilted radial, angular and positive
references gives uniform moments of the retained scalar factor. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 6000000 in
theorem exists_eventually_lintegral_crossoverBulkRetainedScalar_even_pow_le
    {δ τ T εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hT : 0<T)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l r : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) (Z : ∀ n,(J[l n]→G)→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (m : ℕ) (hm : 0<m) :
    let W n := r n+1
    let q n := ‖a n‖^2
    let Ω n := J[l n]→G
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (W n) (k+1))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef)
      (w : ∀ n,Ω n→ℝ≥0∞), (∀ n,Measurable (w n)) →
      ∀ {B : ℝ≥0∞},B≠⊤ → (∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤B) →
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let g (n : ℕ) (S : J[l n]→M) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) S).re)
    let A n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Ω n ↦ u) (Z n) (b n)
    let F₀ (n : ℕ) (u : G) (z : E n) := crossoverBulkNormalizedScalarFactor (a n)
      (ginibreFrameCloseCoordinates z.2.2) u (Z n z.2.1) z.1
    ∃ ε₀>0,∃ R U P C : ℝ≥0∞,R≠⊤ ∧ U≠⊤ ∧ P≠⊤ ∧ C≠⊤ ∧ ∀ ε>0,ε≤ε₀ →
      let p n := crossoverBulkPositiveClippedReferenceDensity (k:=k) (l:=l n) ε (q n) (W n:ℝ)
      let μ' n := (μ n).withDensity (g n)
      let ν' n := (ν n).withDensity (w n)
      let κ' n := (κ n).withDensity (p n)
      ∀ᶠ n in atTop,μ' n univ≤R ∧ ν' n univ≤U ∧ κ' n univ≤P ∧ ∀ u : G,
        (∫⁻ z,ENNReal.ofReal (‖(A n u).indicator (F₀ n u) z‖^(2*m))
          ∂(μ' n).prod ((ν' n).prod (κ' n)))≤C := by
  intro W q Ω ν μ hK w hw B hB hW₂ κ E g Cut F₀
  have hL : ∀ᶠ n in atTop,3≤l n+1 := (hl.eventually_ge_atTop 2).mono fun _ h ↦ by omega
  obtain ⟨H,hH,hEnv⟩ := exists_crossoverBulkRetainedScalar_eventually_envelope hδ l hL a hBulk Z b hb₀ hb
  let K := (m:ℝ)*H
  have hK₀ : 0≤K := mul_nonneg (Nat.cast_nonneg _) hH
  have hQ n : q n≤1-δ := by unfold q; linarith only [hBulk n]
  have hRatio₁ : ∀ᶠ n in atTop,(l n+1:ℝ)/(W n:ℝ)≤τ+1 := by
    simpa only [W,Nat.cast_add,Nat.cast_one] using hRatio.eventually_le_const (lt_add_one τ)
  obtain ⟨R,hR,hRad⟩ := exists_eventually_lintegral_exp_crossoverBulkRadialEnergy_le
    (s:=1) (A:=2*K) hδ hδ₁ (by positivity) zero_le_one k a a₀ ha ha₀ (.of_forall hBulk) l r hl hr hRatio
  obtain ⟨e,_,hHerm,hExp,hZero,hLog⟩ := hChart.reference_log
  obtain ⟨b₀,M₀,hb₀',hb₁,hM,hMem⟩ := hChart.memory_bound
  obtain ⟨U,hU₀,hUE⟩ := exists_eventually_lintegral_exp_crossoverBulkDecodedAngularEnergy_le
    hT hb₀' hb₁ hM.le (A:=8*K) (by positivity) l hl t ht ht₀ hTime ζ hHerm hExp hZero hLog Z
    (fun _ _ ↦ (1:G)) hMem
  obtain ⟨W₀,ε₀,P,hε₀,hP,hPE⟩ := exists_lintegral_exp_crossoverBulkClippedPositiveEnergy_le
    (H:=τ+1) (A:=6*K) hδ hδ₁ (by positivity) k
  let B₀ := B+ENNReal.ofReal U
  have hB₀ : B₀≠⊤ := ENNReal.add_ne_top.mpr ⟨hB,ENNReal.ofReal_ne_top⟩
  refine ⟨ε₀,hε₀,R,B₀,P,2*(R*(B₀*P)),hR,hB₀,hP,ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top hR (ENNReal.mul_ne_top hB₀ hP)),?_⟩
  intro ε hε hε' p μ₁ ν₁ κ₁
  have hWide : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  filter_upwards [hRad,hUE,hRatio₁,hWide.eventually_ge_atTop W₀,hW₂,hEnv,hL]
    with n hRₙ hUₙ hRatioₙ hW₀ₙ hw₂ hEnvₙ hn
  let κ' := κ₁ n
  let Y (u : G) (x : Ω n) := crossoverCenterPhysicalAngularLog u (Z n x)
  have hY (u : G) : Measurable (Y u) := by
    let read (p : G×V[l n]) := crossoverCenterPhysicalAngularLog p.1 p.2
    let point (x : Ω n) : G×V[l n] := (u,Z n x)
    have hRead : Measurable read := measurable_crossoverCenterPhysicalAngularLog (k:=k) (l:=l n)
    have hpoint : Measurable point := measurable_const.prodMk (hZ n)
    change Measurable (read ∘ point)
    exact hRead.comp hpoint
  have hYeq (u : G) (x : Ω n) (i : J[l n]) : ‖Y u x i‖=‖Y 1 x i‖ :=
    (norm_crossoverCenterPhysicalAngularLog_eq u (Z n x) i).trans
      (norm_crossoverCenterPhysicalAngularLog_eq 1 (Z n x) i).symm
  have hSmall (u : G) (z : E n) (hz : z∈Cut n u) (i : J[l n]) : ‖z.1 i-1‖≤1 :=
    (((crossoverBulkPhysicalChartSize_bounds (k:=k) (ginibreFrameCloseCoordinates z.2.2) z.1
      (Y u z.2.1) i).2.1.trans (hz.2 i)).trans hEnvₙ.1)
  let g₀ (x : J[l n]→M) := (crossoverBulkShiftedScalarFirstTrace (a n) x).re
  have hg₀ : Measurable g₀ := Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))
  have hRadM : (∫⁻ x,ENNReal.ofReal (Real.exp
      (g₀ x+(2*K)*ginibreWishartFieldClippedOperatorEnergy x)) ∂μ n)≤R :=
    by simpa only [g₀,one_mul] using hRₙ
  have hPosM := hPE hn hW₀ₙ (Nat.succ_pos _) hRatioₙ (sq_nonneg _) (hQ n) hε hε' (hK n)
  exact crossoverBulkScalarTiltProduct_masses_and_powers
    (μ n) (ν n) κ' g₀ hg₀ (w n) (hw n) Y hY hYeq (Cut n) (F₀ n) hH m hm hSmall
    (hEnvₙ.2) hR hB ENNReal.ofReal_ne_top hP hRadM hw₂ hUₙ hPosM

end NHBandPoisson
