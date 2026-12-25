module

public import NHBandPoisson.CrossoverCompactBridgePrefixCubicGrid
public import NHBandPoisson.CrossoverCompactBridgePhasePrefixLimit
public import NHBandPoisson.CrossoverCompactBridgePrefixFraction
public import NHBandPoisson.CrossoverCompactBridgeLogCutoff
public import NHBandPoisson.CrossoverCompactFreeHeatPhasePrefixLimit
public import NHBandPoisson.CrossoverCompactFreeHeatCubicJointEndpoint
public import NHBandPoisson.CrossoverCompactCubicPrefixCharacteristic

/-! The full cubic has asymptotically the same characteristic function
on the genuine compact heat bridge as on the independent heat array. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 7500000 in
theorem exists_tendsto_integral_crossoverCompactBridgeFreeCubic_sub_zero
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
    let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
    let μ n := ginibreSpectralHeatBridge k (t n) (1+l n)
    let ν n := Measure.pi (fun _ : Fin (L n) ↦ η n)
    ∃ (ζ ζ' : G[k]→M[k]) (ε ε' : ℝ),
      0<ε ∧ ε≤δLog ∧ 0<ε' ∧ ε'≤δLog ∧ Measurable ζ ∧ Measurable ζ' ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val) ∧
      (∀ u,ginibreAngularStepEnergy u<ε' → ζ' u=ginibreHermitianLogNear u.val) ∧
      ∀ ξ : ℝ,
        let F n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x)
        let F' n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ' ∘ x)
        Tendsto (fun n ↦
          (∫ x,compactPhaseCharacter ξ (F n x) ∂μ n)-
          (∫ x,compactPhaseCharacter ξ (F' n x) ∂ν n)) atTop (𝓝 0) := by
  intro L η μ ν
  let T := τ/(2*(1-q₀)/3)
  have hT : 0<T := div_pos hτ (by linarith only [hδ,h₀'])
  have hT₁ : T<2*T := by linarith only [hT]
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
    filter_upwards [hTime'.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime'.eventually_lt_const hT₁]
      with n hn hm
    exact ⟨hn.le,hm.le⟩
  obtain ⟨A,_,B,hB,hTot,hAll⟩ :=
    exists_crossoverCompactCriticalStepBounds hδ q hBulk t ht L hL W hW hScale hRatio
  have hq₁ : 0≤1-δ := by linarith only [hδ']
  have hq₂ : 1-δ<1 := by linarith only [hδ]
  have hW₀ (n : ℕ) : 0≤W n := (hW n).le
  have hWt := hAll.mono fun _ h ↦ h.2.2.2.2
  obtain ⟨ζ,ε,C,hε,hε',hC,hζ,_,_,hExp,_,hSize,hPhase⟩ :=
    exists_eventually_integral_abs_crossoverCompactBridgePhasePrefix_le k hk (half_pos hT)
      (half_lt_self hT) hT₁ hLog hs hq₁ hq₂ hB.le q hBulk l hl t ht ht₀ hTime' W hW₀ hWt
  obtain ⟨ζ',ε',D,hε₂,hε₂',hD,hζ',_,_,hExp',_,hSize',hPhase'⟩ :=
    exists_eventually_integral_abs_crossoverCompactFreeHeatPhasePrefix_le k hk hLog hs hq₁ hq₂ hB.le
      q hBulk L hL t ht ht₀ hTime W hW₀ hWt
  refine ⟨ζ,ζ',ε,ε',hε,hε',hε₂,hε₂',hζ,hζ',fun u hu ↦ (hExp u hu).1,
    fun u hu ↦ (hExp' u hu).1,?_⟩
  intro ξ F F'
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun _ ↦ inferInstance
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let J (ρ : ∀ n,Measure (Fin (L n)→G[k])) (f : ∀ n,(Fin (L n)→G[k])→ℝ) (n : ℕ) :=
    ∫ x,compactPhaseCharacter ξ (f n x) ∂ρ n
  apply Metric.tendsto_nhds.mpr
  intro e he
  let a := e/(10*(2*|ξ|+1))
  have ha : 0<a := div_pos he (by positivity)
  obtain ⟨θ,hθ₀,hθ₁,_,hθErr⟩ :=
    exists_crossoverCompactBridgePrefixFraction hT (div_pos ha (add_pos hC hD))
      (0:unitInterval) (by norm_num)
  have hθ : 0<(θ:ℝ) := by linarith only [hθ₀]
  let m n := crossoverBlockGridIndex (L n) 1 θ
  obtain ⟨hmL,hm,hFrac,hRem⟩ := crossoverCompactBridgePrefixCounts L hPos hL θ hθ hθ₁ t hTime
  have hmle (n : ℕ) : m n≤L n := (hmL n).le
  have hmL' (n : ℕ) : m n≤1+l n := Nat.le_of_lt_succ (hmL n)
  let v : Fin 2→unitInterval := ![0,1]
  have hMon : Monotone v := Fin.monotone_iff_le_succ.mpr (fun i ↦ by fin_cases i; change (0:unitInterval)≤1; exact zero_le_one)
  have hRatio' : Tendsto (fun n ↦ (m n:ℝ)/W n) atTop (𝓝 ((θ:ℝ)*τ)) := by
    refine (hFrac.mul hRatio).congr fun n ↦ ?_
    change ((m n:ℝ)/(L n:ℝ))*((L n:ℝ)/W n)=(m n:ℝ)/W n
    rw [← mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr (hPos n) : 0<(L n:ℝ)).ne']
  obtain ⟨χ,εχ,hεχ,_,hχ,_,_,hχExp,_,_,hχC⟩ :=
    exists_tendsto_integral_crossoverCompactBridgePrefixCubicGrid_sub_zero k hk hδ hδ' h₀ h₀'
      hT (mul_pos (sub_pos.mpr hθ₁) hT) q hq hBulk v hMon rfl rfl t ht ht₀ m (fun n ↦ 1+l n)
      hm hmL' hTime hRem W hW hScale hRatio' δLog s hLog hs
  let P (z : G[k]→M[k]) (n : ℕ) (x : Fin (L n)→G[k]) :=
    crossoverCompactLinearCubicPhase (q n) (W n) (z ∘ x ∘ Fin.castLE (hmle n))
  have hCut := tendsto_measure_crossoverCompactBridgeLog_diff_zero k hk t ht ht₀ l
    (half_pos hT) ((half_lt_self hT).le.trans hT₁.le) hRange ζ χ hε hεχ
    (fun u hu ↦ (hExp u hu).1) (fun u hu ↦ (hχExp u hu).1)
  have hCut' := tendsto_measure_crossoverCompactFreeHeatLog_diff_zero k hk t ht ht₀ L A hTot
    χ ζ' hεχ hε₂ (fun u hu ↦ (hχExp u hu).1) (fun u hu ↦ (hExp' u hu).1)
  have hNear : Tendsto (fun n ↦ dist (J μ (P ζ) n) (J μ (P χ) n)) atTop (𝓝 0) :=
    tendsto_dist_integral_compactPhaseCharacter_prefix_zero_of_log_diff L m hmle μ q W ξ hζ hχ hCut
  have hNear' : Tendsto (fun n ↦ dist (J ν (P χ) n) (J ν (P ζ') n)) atTop (𝓝 0) :=
    tendsto_dist_integral_compactPhaseCharacter_prefix_zero_of_log_diff L m hmle ν q W ξ hχ hζ' hCut'
  have hMid : Tendsto (fun n ↦ dist (J μ (P χ) n) (J ν (P χ) n)) atTop (𝓝 0) := by
    have h := (hχC ξ (1:C(Fin 2→G[k],ℂ))).1
    let J₀ n := ∫ x : Fin (m n)→G[k],compactPhaseCharacter ξ
      (crossoverCompactLinearCubicPhase (q n) (W n) (χ ∘ x)) ∂Measure.pi (fun _ : Fin (m n) ↦ η n)
    change Tendsto (fun n ↦ J μ (P χ) n-J₀ n) atTop (𝓝 0) at h
    have hEq (n : ℕ) : J ν (P χ) n=J₀ n :=
      integral_compactPhaseCharacter_prefix_pi (hmle n) (η n) hχ (q n) (W n) ξ
    have hh := h.norm
    rw [norm_zero] at hh
    refine hh.congr fun n ↦ ?_
    rw [dist_eq_norm,hEq n]
  have hWidth : (2*|ξ|)*(2*a)≤e/5 := by
    have hEq : (10*(2*|ξ|+1))*a=e := by
      dsimp only [a]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (10*(2*|ξ|+1):ℝ)≠0)]
    nlinarith only [hEq,ha]
  have hU := (lt_div_iff₀ (add_pos hC hD)).mp hθErr
  have hS : 0≤Real.sqrt ((1-(θ:ℝ))*T) := Real.sqrt_nonneg _
  have he₅ : 0<e/5 := by positivity
  filter_upwards [hPhase θ hθ₀ hθ₁ m hmle hFrac a ha,hPhase' θ hθ₀ hθ₁ m hmle hFrac a ha,
    hNear.eventually_lt_const he₅,hMid.eventually_lt_const he₅,hNear'.eventually_lt_const he₅]
    with n hBnd hBnd' h₁ h₂ h₃
  have hBnd₀ : (∫ x,|F n x-P ζ n x| ∂μ n)≤2*a :=
    hBnd.trans (by nlinarith only [hU,hS,hD])
  have hBnd₀' : (∫ x,|F' n x-P ζ' n x| ∂ν n)≤2*a :=
    hBnd'.trans (by nlinarith only [hU,hS,hC])
  have hLeft : dist (J μ F n) (J μ (P ζ) n)≤e/5 :=
    (dist_integral_compactPhaseCharacter_prefix_le (Fin.castLE (hmle n)) (μ n) hζ hs.le hSize
      (q n) (W n) ξ).trans ((mul_le_mul_of_nonneg_left hBnd₀ (by positivity)).trans hWidth)
  have hRight : dist (J ν (P ζ') n) (J ν F' n)≤e/5 := by
    rw [dist_comm]
    exact (dist_integral_compactPhaseCharacter_prefix_le (Fin.castLE (hmle n)) (ν n) hζ' hs.le hSize'
      (q n) (W n) ξ).trans ((mul_le_mul_of_nonneg_left hBnd₀' (by positivity)).trans hWidth)
  have hA := dist_triangle (J μ F n) (J μ (P ζ) n) (J ν F' n)
  have hB := dist_triangle (J μ (P ζ) n) (J μ (P χ) n) (J ν F' n)
  have hC := dist_triangle (J μ (P χ) n) (J ν (P χ) n) (J ν F' n)
  have hD := dist_triangle (J ν (P χ) n) (J ν (P ζ') n) (J ν F' n)
  change dist (J μ F n-J ν F' n) 0 < e
  rw [dist_eq_norm,sub_zero,← dist_eq_norm]
  linarith only [hA,hB,hC,hD,hLeft,h₁,h₂,h₃,hRight]

end NHBandPoisson
