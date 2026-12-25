module

public import NHBandPoisson.CrossoverCompactBridgeHaarFilterLimit
public import NHBandPoisson.CrossoverCompactStandardFilterCoordinates
public import NHBandPoisson.CrossoverCyclicInverseStability
public import NHBandPoisson.GinibreAngularFilterUniform

/-! The compact Haar quadratic limit is stable under converging
angular filter coefficients and holds in the physical coordinates. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6500000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_haarPhysicalInverseScore
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (a b : ℕ→ℝ) {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hβ : ∀ᶠ n in atTop,1/2≤b n) (hβ₀ : 1/2≤b₀) (hα₀ : |-a₀/b₀|<1) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ D>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (D*Real.sqrt t)) ∧
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) := ∑ i,crossoverCompactHaarLogQuadratic
        (ginibreHermitianCoordinateReadout k
          (ginibreCyclicLinearFilterInverse (finRotate (l n+1)).symm (a n) (b n) (l n+1) (ζ ∘ x) i))
      let C := T*((b₀⁻¹)^2/(1-(-a₀/b₀)^2)*(-2*crossoverCompactHeatTimeCoefficient k))
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-C| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hFixed⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_haarInverseScore
      k hk hδ hs hT l t ht ht₀ hTime hl a₀ b₀ hβ₀ hα₀
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro ν Z C e he
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let y n := crossoverCompactStandardizedLog ζ (t n)
  let Q := crossoverCompactStandardHaarQuadratic k
  let p (n : ℕ) : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
  let X n (x : Fin (l n+1)→G[k]) := t n*∑ i,Q
    (ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (y n ∘ x) i)
  let Y n (x : Fin (l n+1)→G[k]) := t n*∑ i,Q
    (ginibreCyclicLinearFilterInverse (p n) a₀ b₀ (l n+1) (y n ∘ x) i)
  have hZ (n : ℕ) (x : Fin (l n+1)→G[k]) : Z n x=X n x := by
    dsimp only [Z,X,Q,y,p]
    simp only [crossoverCompactHaarLogQuadratic_cyclicInverse_standardizedLog _ (ht n),← Finset.mul_sum]
  simp only [hZ]
  let r := (|-a₀/b₀| + 1)/2
  have hr : r<1 := by dsimp only [r]; linarith
  have hRat₀ : |-a₀/b₀|<r := by dsimp only [r]; linarith
  have hRat : ∀ᶠ n in atTop, |-a n/b n|≤r :=
    ((ha.neg.div hb (by linarith)).abs.eventually_lt_const hRat₀).mono fun _ h ↦ h.le
  obtain ⟨D,hD,hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨B,hB,hBridge⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 2 hD.le hMom₂
  obtain ⟨A,hA,hScore⟩ := exists_abs_crossoverCompactStandardHaarQuadratic_sub_le k
  let B₁ := 2*B/(1-r)^2
  let B₂ := (2/(1-r)^2)^2*B
  let D₁ := (A/2)*(B₂^2+2*B₁^2)
  let err n := |a₀-a n| + |b₀-b n| + t n
  have hB₁ : 0≤B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0≤B₂ := by dsimp only [B₂]; positivity
  have hD₁ : 0≤D₁ := by dsimp only [D₁]; positivity
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h := ((ha.const_sub a₀).abs.add (hb.const_sub b₀).abs).add ht₀
    simpa only [err,sub_self,abs_zero,add_zero] using h
  let E (K : ℕ) := (1/2:ℝ)^K
  have hE : Tendsto E atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_measureReal_abs_of_meanApproximation ν X (fun _ ↦ Y) (fun _ ↦ C) E
    tendsto_const_nhds hE (fun _ b hb ↦ hFixed b hb) _ he
  intro K
  have hSmall : ∀ᶠ n in atTop,(T+1)*D₁*err n≤E K := by
    have h := hErr.const_mul ((T+1)*D₁)
    rw [mul_zero] at h
    exact h.eventually_le_const (by dsimp only [E]; positivity)
  filter_upwards [hBridge,hRat,hβ,hSmall,hTime.eventually_le_const (show T<T+1 by linarith)]
    with n hn hα hβn hSmall hTot
  let z (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := y n (x i)
  let U (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (y n ∘ x) i
  let V (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    ginibreCyclicLinearFilterInverse (p n) a₀ b₀ (l n+1) (y n ∘ x) i
  have hPos : 0<err n := add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ht n)
  have hTwo : (1:ℝ≥0∞)≤2 := by norm_num
  have hD₂ (i : Fin (l n+1)) :
      Integrable (fun x ↦ Q (U i x)-Q (V i x)) (ν n) ∧
        (∫ x,|Q (U i x)-Q (V i x)| ∂ν n)≤D₁*err n := by
    have hU := (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le (ν n) hTwo (p n) z hB hn
      hβn hα hr (Nat.succ_pos (l n)) (Nat.zero_le (l n+1)) i).1
    have hV := (memLp_and_eLpNorm_crossoverCyclicInverse_tail_le (ν n) hTwo (p n) z hB hn
      hβ₀ hRat₀.le hr (Nat.succ_pos (l n)) (Nat.zero_le (l n+1)) i).1
    have hUV := memLp_and_eLpNorm_crossoverCyclicInverse_parameter_sub_le (ν n) hTwo (p n) z hB hn
      hβn hβ₀ hα hRat₀.le hr (Nat.succ_pos _) (ginibreFinRotateSymm_iterate_cycle (l n)) i
    have hUV' : eLpNorm (U i-V i) 2 (ν n)≤ENNReal.ofReal (B₂*err n) :=
      hUV.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ht n).le) hB₂))
    have h := integrable_and_integral_abs_crossoverScore_sub_le (ν n) Q
      (continuous_crossoverCompactStandardHaarQuadratic k) (show 0<(1:ℕ) by decide) hA
      (by simpa only [pow_one] using hScore) (U i) (V i) hB₁ hB₂ hPos
      hU.1 hV.1 hUV.1 hU.2 hV.2 hUV'
    exact ⟨h.1,by simpa only [Nat.mul_one,D₁] using h.2⟩
  have h := integrable_and_integral_abs_crossoverScoreSum_sub_le (ν n) Q U V (t n) hD₂
  refine ⟨h.1,h.2.trans ?_⟩
  rw [abs_of_pos (ht n),Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (T+1)*(D₁*err n) := mul_le_mul_of_nonneg_right
      ((mul_comm _ _).trans_le hTot) (mul_nonneg hD₁ hPos.le)
    _ = (T+1)*D₁*err n := by ring
    _ ≤ E K := hSmall

end NHBandPoisson
