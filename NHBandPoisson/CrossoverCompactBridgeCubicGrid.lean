module

public import NHBandPoisson.CrossoverCompactBridgePrefixCubicGrid
public import NHBandPoisson.CrossoverCompactBridgePhasePrefixLimit
public import NHBandPoisson.CrossoverCompactBridgeLogCutoff
public import NHBandPoisson.CrossoverCompactBridgePrefixFraction
public import NHBandPoisson.CrossoverCompactBridgeRescaledGrid
public import NHBandPoisson.CrossoverCompactCubicBoundedLog
public import NHBandPoisson.CrossoverCompactFreeHeatCubicJointEndpoint
public import NHBandPoisson.CompactCharacteristicApproximation
public import NHBandPoisson.CompactPhaseCharacteristicLimit

/-! On the genuine compact heat bridge the full cyclic cubic
asymptotically factorizes against all fixed interior grid tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_integral_crossoverCompactBridgeCubicGrid_sub_zero
    (k : ℕ) (hk : 0<k) {δ q₀ τ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hScale : ∀ᶠ n in atTop,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (δLog s : ℝ) (hLog : 0<δLog) (hs : 0<s) :
    let L n := 1+l n+1
    let μ n := ginibreSpectralHeatBridge k (t n) (1+l n)
    ∃ (ζ : G[k]→M[k]) (ε : ℝ),
      0<ε ∧ ε≤δLog ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,ginibreMatrixOperatorNorm (ζ u)≤s) ∧
      ∀ {r : ℕ} (v : Fin (r+1)→unitInterval),Monotone v → v 0=0 → (v (Fin.last r):ℝ)<1 →
        ∀ (ξ : ℝ) (g : C(Fin (r+1)→G[k],ℂ)),
        let U n (x : Fin (L n)→G[k]) := crossoverCompactFreeHeatGrid v x
        let F n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let c n (x : Fin (L n)→G[k]) := compactPhaseCharacter ξ (F n x)
        Tendsto (fun n ↦ (∫ x,c n x*g (U n x) ∂μ n)-
          (∫ x,c n x ∂μ n)*(∫ x,g (U n x) ∂μ n)) atTop (𝓝 0) := by
  intro L μ
  classical
  let T := τ/(2*(1-q₀)/3)
  have hT₀ : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
  have hPos (n : ℕ) : 0<L n := by dsimp only [L]; omega
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hl.eventually_ge_atTop j] with n hn
    dsimp only [L]
    omega
  have hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T) :=
    tendsto_crossoverCompactCriticalHeatTime hδ h₀' q hq (hBulk.mono fun _ h ↦ h.2) t L W hW hScale hRatio
  have hTime' : Tendsto (fun n ↦ (l n+2:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime.congr fun n ↦ ?_
    dsimp only [L]
    push_cast
    ring
  have hRange : ∀ᶠ n in atTop,T/2≤(l n+2:ℝ)*t n ∧ (l n+2:ℝ)*t n≤2*T := by
    filter_upwards [hTime'.eventually (Ioi_mem_nhds (half_lt_self hT₀)),
      hTime'.eventually_lt_const (show T<2*T by linarith only [hT₀])] with n hn hm
    exact ⟨hn.le,hm.le⟩
  have hCrit : ∀ᶠ n in atTop,1≤1+l n ∧ T/2≤((1+l n:ℕ)+1:ℝ)*t n ∧ ((1+l n:ℕ)+1:ℝ)*t n≤2*T := by
    filter_upwards [hRange] with n hn
    have hEq : ((1+l n:ℕ)+1:ℝ)*t n=(l n+2:ℝ)*t n := by push_cast; ring
    rw [hEq]
    exact ⟨by omega,hn⟩
  obtain ⟨A,hA,B,hB,hTot,hAll⟩ :=
    exists_crossoverCompactCriticalStepBounds hδ q hBulk t ht L hL W hW hScale hRatio
  obtain ⟨ζ,ε,C,hε,hε',hC,hζ,hOdd,hHerm,hExp,hZero,hSize,hPhase⟩ :=
    exists_eventually_integral_abs_crossoverCompactBridgePhasePrefix_le k hk (half_pos hT₀)
      (half_lt_self hT₀) (show T<2*T by linarith only [hT₀]) hLog hs (by linarith only [h₀,h₀'])
      (by linarith only [hδ]) hB.le q hBulk l hl t ht ht₀ hTime' W (fun n ↦ (hW n).le)
      (hAll.mono fun _ h ↦ h.2.2.2.2)
  refine ⟨ζ,ε,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,?_⟩
  intro r v hMon hv₀ hv₁ ξ g U F c
  let : ∀ n,IsProbabilityMeasure (μ n) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (1+l n)
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverCompactFreeHeatGrid v
  have hZ (n : ℕ) : Measurable (fun x : Fin (L n)→G[k] ↦ ζ ∘ x) :=
    measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp (hZ n)
  have hc (n : ℕ) : Measurable (c n) := (measurable_compactPhaseCharacter ξ).comp (hF n)
  have hc₁ (n : ℕ) (x : Fin (L n)→G[k]) : ‖c n x‖≤1 := (norm_compactPhaseCharacter _ _).le
  change Tendsto (fun n ↦ compactCharacteristicCovarianceCLM (μ n) (hU n) (hc n) (hc₁ n) g) atTop (𝓝 0)
  apply tendsto_compactCharacteristicCovariance_of_small_errors μ U c hU hc hc₁ g
  intro e he
  let a := e/(4*(2*|ξ|+1))
  have ha : 0<a := div_pos he (by positivity)
  obtain ⟨θ,hθ₀,hθ₁,hθv,hθErr⟩ := exists_crossoverCompactBridgePrefixFraction hT₀ (div_pos ha hC) (v (Fin.last r)) hv₁
  have hθ : 0<(θ:ℝ) := by linarith only [hθ₀]
  have hv (i : Fin (r+1)) : v i≤θ := (hMon (Fin.le_last i)).trans hθv
  let m n := crossoverBlockGridIndex (L n) 1 θ
  obtain ⟨hmL,hm,hFrac,hRem⟩ := crossoverCompactBridgePrefixCounts L hPos hL θ hθ hθ₁ t hTime
  have hmL' (n : ℕ) : m n≤1+l n := Nat.le_of_lt_succ (hmL n)
  let pre (n : ℕ) (x : Fin (L n)→G[k]) := x ∘ Fin.castLE (hmL n).le
  let v' := crossoverCompactRescaledPrefixGrid θ hθ v hv
  have hVMon : Monotone v' := monotone_crossoverCompactRescaledPrefixGrid θ hθ v hv hMon
  have hV₀ : v' 0=0 := crossoverCompactRescaledPrefixGrid_zero θ hθ v hv hv₀
  have hV₁ : v' (Fin.last (r+1))=1 := crossoverCompactRescaledPrefixGrid_last θ hθ v hv
  have hRatio' : Tendsto (fun n ↦ (m n:ℝ)/W n) atTop (𝓝 ((θ:ℝ)*τ)) := by
    refine (hFrac.mul hRatio).congr fun n ↦ ?_
    have hne := (Nat.cast_pos.mpr (hPos n) : 0<(L n:ℝ)).ne'
    change ((m n:ℝ)/(L n:ℝ))*((L n:ℝ)/W n)=(m n:ℝ)/W n
    rw [← mul_div_assoc,div_mul_cancel₀ _ hne]
  obtain ⟨ζ',ε',hε₂,_,hζ',_,_,hExp',_,_,hCov⟩ :=
    exists_tendsto_integral_crossoverCompactBridgePrefixCubicGrid_sub_zero k hk hδ hδ' h₀ h₀'
      hT₀ (mul_pos (sub_pos.mpr hθ₁) hT₀) q hq hBulk v' hVMon hV₀ hV₁ t ht ht₀
      m (fun n ↦ 1+l n) hm hmL' hTime hRem W hW hScale hRatio' δLog s hLog hs
  let V n (x : Fin (L n)→G[k]) := crossoverCompactRetainedHeatGrid θ hθ v hv x
  let F₁ n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ pre n x)
  let F₂ n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ' ∘ pre n x)
  let d n (x : Fin (L n)→G[k]) := compactPhaseCharacter ξ (F₂ n x)
  have hV (n : ℕ) : Measurable (V n) := measurable_crossoverCompactRetainedHeatGrid θ hθ v hv
  have hZ₁ (n : ℕ) : Measurable (fun x : Fin (L n)→G[k] ↦ ζ ∘ pre n x) :=
    measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply (Fin.castLE (hmL n).le i))
  have hZ₂ (n : ℕ) : Measurable (fun x : Fin (L n)→G[k] ↦ ζ' ∘ pre n x) :=
    measurable_pi_iff.mpr fun i ↦ hζ'.comp (measurable_pi_apply (Fin.castLE (hmL n).le i))
  have hF₁ (n : ℕ) : Measurable (F₁ n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp (hZ₁ n)
  have hF₂ (n : ℕ) : Measurable (F₂ n) :=
    (measurable_crossoverCompactLinearCubicPhase _ _).comp (hZ₂ n)
  have hd (n : ℕ) : Measurable (d n) := (measurable_compactPhaseCharacter ξ).comp (hF₂ n)
  have hd₁ (n : ℕ) (x : Fin (L n)→G[k]) : ‖d n x‖≤1 := (norm_compactPhaseCharacter _ _).le
  refine ⟨V,d,hV,hd,hd₁,?_,?_⟩
  · have hGrid := tendsto_integral_norm_crossoverCompactRetainedHeatGrid_sub_zero
      k hk θ hθ v hv (fun n ↦ 1+l n) t ht ht₀ (half_pos hT₀)
      (show T/2≤2*T by linarith only [hT₀]) hCrit g
    have hCut := tendsto_measure_crossoverCompactBridgeLog_diff_zero k hk t ht ht₀ l
      (half_pos hT₀) (show T/2≤2*T by linarith only [hT₀]) hRange
      ζ ζ' hε hε₂ (fun u hu ↦ (hExp u hu).1) (fun u hu ↦ (hExp' u hu).1)
    let Z (n : ℕ) (x : Fin (L n)→G[k]) := ζ ∘ x
    let Z' (n : ℕ) (x : Fin (L n)→G[k]) := ζ' ∘ x
    let Q (n : ℕ) (z : Fin (L n)→M[k]) :=
      crossoverCompactLinearCubicPhase (q n) (W n) (z ∘ Fin.castLE (hmL n).le)
    have hRare := tendsto_integral_norm_compactPhaseCharacter_zero_of_readout_diff μ ξ Z Z' Q hF₁ hF₂ hCut
    have hPhi := hPhase (θ:ℝ) hθ₀ hθ₁ m (fun n ↦ (hmL n).le) hFrac a ha
    filter_upwards [hGrid.eventually_lt_const he,hRare.eventually_lt_const (half_pos he),hPhi] with n hg hr hn
    refine ⟨hg.le,?_⟩
    have hFb : Integrable (F n) (μ n) :=
      integrable_crossoverCompactLinearCubicPhase_of_bounded _ _ _ (hZ n) hs.le (fun x i ↦ hSize (x i))
    have hF₁b : Integrable (F₁ n) (μ n) :=
      integrable_crossoverCompactLinearCubicPhase_of_bounded _ _ _ (hZ₁ n) hs.le (fun x i ↦ hSize (pre n x i))
    have hFirst := integral_norm_compactPhaseCharacter_sub_le (μ n) ξ (hF n) (hF₁ n) ((hFb.sub hF₁b).abs)
    have hBound : (∫ x,|F n x-F₁ n x| ∂μ n)≤2*a := by
      refine hn.trans ?_
      have hh := (lt_div_iff₀ hC).mp hθErr
      nlinarith only [hh]
    have hWidth : (2*|ξ|)*(2*a)≤e/2 := by
      have hEq : (4*(2*|ξ|+1))*a=e := by
        dsimp only [a]
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (4*(2*|ξ|+1):ℝ)≠0)]
      nlinarith only [hEq,ha]
    have hFirst' := hFirst.trans ((mul_le_mul_of_nonneg_left hBound (by positivity)).trans hWidth)
    have hI₀ := integrable_norm_compactPhaseCharacter_sub (μ n) ξ (hF n) (hF₂ n)
    have hI₁ := integrable_norm_compactPhaseCharacter_sub (μ n) ξ (hF n) (hF₁ n)
    have hI₂ := integrable_norm_compactPhaseCharacter_sub (μ n) ξ (hF₁ n) (hF₂ n)
    calc
      _ ≤ ∫ x,‖compactPhaseCharacter ξ (F n x)-compactPhaseCharacter ξ (F₁ n x)‖+
          ‖compactPhaseCharacter ξ (F₁ n x)-compactPhaseCharacter ξ (F₂ n x)‖ ∂μ n := by
        refine integral_mono hI₀ (hI₁.add hI₂) (fun x ↦ ?_)
        simp only [c,d,← dist_eq_norm]
        exact dist_triangle _ _ _
      _ ≤ e := by
        rw [integral_add hI₁ hI₂]
        exact (add_le_add hFirst' hr.le).trans_eq (add_halves e)
  · let π : C(Fin (r+2)→G[k],Fin (r+1)→G[k]) := ⟨fun u i ↦ u i.castSucc,
      continuous_pi fun i ↦ continuous_apply i.castSucc⟩
    let g' : C(Fin (r+2)→G[k],ℂ) := g.comp π
    have hTest (n : ℕ) (x : Fin (L n)→G[k]) :
        g' (crossoverCompactFreeHeatGrid v' (pre n x))=g (V n x) := by
      apply congrArg g
      funext i
      exact crossoverCompactRescaledPrefixGrid_projection θ hθ v hv x i
    have hP := (hCov ξ g').2
    change Tendsto (fun n ↦
      (∫ x,d n x*g' (crossoverCompactFreeHeatGrid v' (pre n x)) ∂μ n)-
        (∫ x,d n x ∂μ n)*(∫ x,g' (crossoverCompactFreeHeatGrid v' (pre n x)) ∂μ n))
      atTop (𝓝 0) at hP
    simpa only [hTest,compactCharacteristicCovarianceCLM_apply] using hP

end NHBandPoisson
