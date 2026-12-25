module

public import NHBandPoisson.CrossoverCompactBridgeGaussianBlockLimit
public import NHBandPoisson.CrossoverCompactBridgeStandardMoment
public import NHBandPoisson.CrossoverAdjacentCyclicReadout
public import NHBandPoisson.CrossoverAdjacentGaussianMean
public import NHBandPoisson.CrossoverAdjacentInverseLp
public import NHBandPoisson.CrossoverPolynomialScoreMoment
public import NHBandPoisson.CrossoverApproximationInProbability

/-! Scaled averages of adjacent filtered scores on the compact bridge
converge to the stationary adjacent Gaussian means. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

set_option maxHeartbeats 10000000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_adjacentInverseScore
    (k : ℕ) (hk : 0<k) {δ s T A : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t w : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*w n) atTop (𝓝 A))
    (hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(w n)^2) atTop (𝓝 0))
    (a b : ℝ) (hb : 1/2≤b) (ha : |-a/b|<1) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (m : ℕ),0<m → ∀ (D : ℝ),0≤D → ∀ (F : V[k]×V[k]→ℝ),Continuous F →
      (∀ x,‖F x‖≤D*‖x‖^(m+1)) →
      (∀ x y,|F x-F y|≤D*(max ‖x‖ ‖y‖)^m*‖x-y‖) →
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      let d := -a/b
      let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
      let c := A*(∫ x,F (r • x.2,b⁻¹ • x.1+(d*r) • x.2) ∂γ.prod γ)
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        let p : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
        let y := ginibreCyclicLinearFilterInverse p a b (l n+1) (crossoverCompactStandardizedLog ζ (t n) ∘ x)
        w n*∑ i,F (y (p i),y i)
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-c| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hBlocks⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_gaussianBlockScore
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro m hm D hD F hF hGrowth hLocal γ d r c ν Z e he
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let y n := crossoverCompactStandardizedLog ζ (t n)
  let p (n : ℕ) : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
  let f (K : ℕ) (x : Fin (K+1)→V[k]) := F (crossoverAdjacentWindowReadout d b⁻¹ x)
  let c₀ (K : ℕ) := A*(∫ x,f K x ∂Measure.pi (fun _ : Fin (K+1) ↦ γ))
  let Y (K n : ℕ) (x : Fin (l n+1)→G[k]) :=
    let v N := ginibreCyclicGeometricSum (p n) d N (y n ∘ x)
    w n*∑ i,F (b⁻¹ • v K (p n i),b⁻¹ • v (K+1) i)
  have hc : Tendsto c₀ atTop (𝓝 c) :=
    (tendsto_integral_crossoverAdjacentWindowReadout_gaussian d b⁻¹ ha F hF
      (Nat.succ_pos m) hD hGrowth).const_mul A
  have hY' (K : ℕ) (g : ℝ) (hg : 0<g) :
      Tendsto (fun n ↦ (ν n).real {x | g < |Y K n x-c₀ K| }) atTop (𝓝 0) := by
    obtain ⟨C,hC,hG⟩ := exists_norm_comp_crossoverAdjacentWindowReadout_le (N:=K) F hD hGrowth d b⁻¹
    have hCont : Continuous (f K) := by
      have hEq : f K=F ∘ crossoverAdjacentWindowReadoutCLM d b⁻¹ :=
        funext fun x ↦ congrArg F (crossoverAdjacentWindowReadoutCLM_apply d b⁻¹ x).symm
      rw [hEq]
      exact hF.comp (crossoverAdjacentWindowReadoutCLM d b⁻¹).continuous
    refine (hBlocks K (m+1) (Nat.succ_pos m) C hC (f K) hCont hG g hg).congr' ?_
    filter_upwards [hl.eventually_ge_atTop K] with n hn
    have hLarge : K+1≤l n+1 := by omega
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,dite_eq_left hLarge]
    have hRead := sum_crossoverCyclicBlockScore_adjacent_eq hLarge (y n ∘ x) d b⁻¹ F
    change (∑ i,crossoverCyclicBlockScore hLarge (fun z ↦ f K (y n ∘ z)) x i)=_ at hRead
    rw [hRead]
  obtain ⟨C₁,hC₁,hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨C₂,hC₂,hMomₘ⟩ := hMom (2*m) (by omega)
  obtain ⟨B₁,hB₁,hMarg₁⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 2 hC₁.le hMom₂
  obtain ⟨B₂,hB₂,hMarg₂⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ (2*m) hC₂.le hMomₘ
  let B := max B₁ B₂
  have hB : 0≤B := hB₁.trans (le_max_left _ _)
  let ρ := (|d|+1)/2
  have hρ₀ : 0<ρ := by dsimp only [ρ]; positivity
  have hρ : ρ<1 := by dsimp only [ρ]; linarith
  have hRat : |d|≤ρ := by dsimp only [ρ]; linarith
  let M := 4*B/(1-ρ)^2
  let D₁ := (D/2)*((2*M)^2+2*M^(2*m))
  have hM : 0≤M := by dsimp only [M]; positivity
  have hD₁ : 0≤D₁ := by dsimp only [D₁]; positivity
  let E (K : ℕ) := (|A|+1)*D₁*ρ^K
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ).const_mul ((|A|+1)*D₁)
  have hW : ∀ᶠ n in atTop,|w n| *(l n+1:ℝ)≤|A|+1 := by
    have h := hScale.abs.eventually_le_const (show |A| < |A| + 1 by linarith)
    filter_upwards [h] with n hn
    rwa [abs_mul,abs_of_nonneg (by positivity : 0≤(l n+1:ℝ)),mul_comm] at hn
  apply tendsto_measureReal_abs_of_meanApproximation ν Z Y c₀ E hc hE hY' _ he
  intro K
  filter_upwards [hMarg₁,hMarg₂,hW,hl.eventually_ge_atTop K] with n hn₁ hn₂ hWn hKn
  let u (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := y n (x i)
  let U (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    let v := ginibreCyclicLinearFilterInverse (p n) a b (l n+1) (y n ∘ x)
    (v (p n i),v i)
  let V (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    let v N := ginibreCyclicGeometricSum (p n) d N (y n ∘ x)
    (b⁻¹ • v K (p n i),b⁻¹ • v (K+1) i)
  have hBound (i : Fin (l n+1)) :
      Integrable (fun x ↦ F (U i x)-F (V i x)) (ν n) ∧
      (∫ x,|F (U i x)-F (V i x)| ∂ν n)≤D₁*ρ^K := by
    have h₂ := memLp_and_eLpNorm_crossoverAdjacentInverse_tail_le (ν n) (by norm_num : (1:ℝ≥0∞)≤2)
      (p n) u hB (fun j ↦ ⟨(hn₁ j).1,(hn₁ j).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩)
      hb hRat hρ (show K+1≤l n+1 by omega) i
    have hP : (1:ℝ≥0∞)≤((2*m:ℕ):ℝ≥0∞) := by exact_mod_cast (show 1≤2*m by omega)
    have hₘ := memLp_and_eLpNorm_crossoverAdjacentInverse_tail_le (ν n) hP
      (p n) u hB (fun j ↦ ⟨(hn₂ j).1,(hn₂ j).2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩)
      hb hRat hρ (show K+1≤l n+1 by omega) i
    exact integrable_and_integral_abs_crossoverScore_sub_le (ν n) F hF hm hD hLocal (U i) (V i)
      hM (by positivity : 0≤2*M) (pow_pos hρ₀ K) hₘ.1.1 hₘ.2.1.1 h₂.2.2.1 hₘ.1.2 hₘ.2.1.2 h₂.2.2.2
  have h := integrable_and_integral_abs_crossoverScoreSum_sub_le (ν n) F U V (w n) hBound
  refine ⟨h.1,h.2.trans ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul_of_nonneg_right hWn (mul_nonneg hD₁ (pow_nonneg hρ₀.le _))).trans_eq (by dsimp only [E]; ring)

end NHBandPoisson
