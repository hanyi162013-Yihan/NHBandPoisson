module

public import NHBandPoisson.CrossoverCompactBridgeAdjacentScore
public import NHBandPoisson.CrossoverCyclicInverseStability
public import NHBandPoisson.GinibreAngularFilterUniform

/-! The adjacent filtered score limit persists under converging
filter coefficients in a common strict contraction range. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

theorem tendsto_ginibreAngularIncrementWeight_of_bulk {q₀ : ℝ} (h₀ : q₀<1)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n ↦ ginibreAngularIncrementWeight (q n)) atTop (𝓝 (ginibreAngularIncrementWeight q₀)) := by
  have hDen : 3*(1-q₀)≠0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h₀.ne')
  have hRatio := (hq.const_add 1).div ((hq.const_sub 1).const_mul 3) hDen
  exact ((Real.continuous_sqrt.continuousAt.tendsto.comp hRatio).const_sub 1).div_const 2

set_option maxHeartbeats 10500000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_adjacentVaryingScore
    (k : ℕ) (hk : 0<k) {δ s T A : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t w : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*w n) atTop (𝓝 A))
    (hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(w n)^2) atTop (𝓝 0))
    (a b : ℕ→ℝ) {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hβ : ∀ᶠ n in atTop,1/2≤b n) (hβ₀ : 1/2≤b₀) (hα₀ : |-a₀/b₀|<1) :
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
      let d := -a₀/b₀
      let r := Real.sqrt ((b₀⁻¹)^2/(1-d^2))
      let c := A*(∫ x,F (r • x.2,b₀⁻¹ • x.1+(d*r) • x.2) ∂γ.prod γ)
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        let p : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
        let y := ginibreCyclicLinearFilterInverse p (a n) (b n) (l n+1)
          (crossoverCompactStandardizedLog ζ (t n) ∘ x)
        w n*∑ i,F (y (p i),y i)
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-c| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hFixed⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_adjacentInverseScore
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall a₀ b₀ hβ₀ hα₀
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro m hm D hD F hF hGrowth hLocal γ d r c ν Z e he
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let y n := crossoverCompactStandardizedLog ζ (t n)
  let p (n : ℕ) : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
  let Y n (x : Fin (l n+1)→G[k]) :=
    let v := ginibreCyclicLinearFilterInverse (p n) a₀ b₀ (l n+1) (y n ∘ x)
    w n*∑ i,F (v (p n i),v i)
  have hY : ∀ b>0,Tendsto (fun n ↦ (ν n).real {x | b < |Y n x-c| }) atTop (𝓝 0) :=
    hFixed m hm D hD F hF hGrowth hLocal
  let ρ := (|d|+1)/2
  have hρ : ρ<1 := by dsimp only [ρ,d]; linarith
  have hRat₀ : |d|<ρ := by dsimp only [ρ,d]; linarith
  have hRat : ∀ᶠ n in atTop,|-a n/b n|≤ρ :=
    ((ha.neg.div hb (by linarith)).abs.eventually_lt_const hRat₀).mono fun _ h ↦ h.le
  obtain ⟨C₁,hC₁,hMom₂⟩ := hMom 2 (by decide)
  obtain ⟨C₂,hC₂,hMomₘ⟩ := hMom (2*m) (by omega)
  obtain ⟨B₁,hB₁,hMarg₁⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 2 hC₁.le hMom₂
  obtain ⟨B₂,hB₂,hMarg₂⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ (2*m) hC₂.le hMomₘ
  let M := 4*B₂/(1-ρ)^2
  let V := (2/(1-ρ)^2)^2*B₁
  let J := (D/2)*((2*V)^2+2*M^(2*m))
  have hM : 0≤M := by dsimp only [M]; positivity
  have hV : 0≤V := by dsimp only [V]; positivity
  have hJ : 0≤J := by dsimp only [J]; positivity
  let err n := |a₀-a n| + |b₀-b n| + t n
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h := ((ha.const_sub a₀).abs.add (hb.const_sub b₀).abs).add ht₀
    simpa only [err,sub_self,abs_zero,add_zero] using h
  have hW : ∀ᶠ n in atTop,|w n| *(l n+1:ℝ)≤|A|+1 := by
    have h := hScale.abs.eventually_le_const (show |A| < |A| + 1 by linarith)
    filter_upwards [h] with n hn
    rwa [abs_mul,abs_of_nonneg (by positivity : 0≤(l n+1:ℝ)),mul_comm] at hn
  let E (K : ℕ) := (1/2:ℝ)^K
  have hE : Tendsto E atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_measureReal_abs_of_meanApproximation ν Z (fun _ ↦ Y) (fun _ ↦ c) E
    tendsto_const_nhds hE (fun _ b hb ↦ hY b hb) _ he
  intro K
  have hSmall : ∀ᶠ n in atTop,(|A|+1)*J*err n≤E K := by
    have h := hErr.const_mul ((|A|+1)*J)
    rw [mul_zero] at h
    exact h.eventually_le_const (by dsimp only [E]; positivity)
  filter_upwards [hMarg₁,hMarg₂,hRat,hβ,hW,hSmall] with n hn₁ hn₂ hα hβn hWn hSmall
  let z (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := y n (x i)
  let U (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    ginibreCyclicLinearFilterInverse (p n) (a n) (b n) (l n+1) (y n ∘ x) i
  let W (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    ginibreCyclicLinearFilterInverse (p n) a₀ b₀ (l n+1) (y n ∘ x) i
  let U₂ (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := (U (p n i) x,U i x)
  let W₂ (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) := (W (p n i) x,W i x)
  have hPos : 0<err n := add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) (ht n)
  have hTwo : (1:ℝ≥0∞)≤2 := by norm_num
  have hP : (1:ℝ≥0∞)≤((2*m:ℕ):ℝ≥0∞) := by exact_mod_cast (show 1≤2*m by omega)
  have hΔ (i : Fin (l n+1)) : MemLp (U i-W i) 2 (ν n) ∧
      eLpNorm (U i-W i) 2 (ν n)≤ENNReal.ofReal (V*err n) := by
    have h := memLp_and_eLpNorm_crossoverCyclicInverse_parameter_sub_le (ν n) hTwo (p n) z hB₁ hn₁
      hβn hβ₀ hα hRat₀.le hρ (Nat.succ_pos _) (ginibreFinRotateSymm_iterate_cycle (l n)) i
    exact ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ht n).le) hV))⟩
  have hBound (i : Fin (l n+1)) :
      Integrable (fun x ↦ F (U₂ i x)-F (W₂ i x)) (ν n) ∧
        (∫ x,|F (U₂ i x)-F (W₂ i x)| ∂ν n)≤J*err n := by
    have hSites : 0+1≤l n+1 := by omega
    have hU := (memLp_and_eLpNorm_crossoverAdjacentInverse_tail_le (ν n) hP (p n) z hB₂ hn₂
      hβn hα hρ hSites i).1
    have hW := (memLp_and_eLpNorm_crossoverAdjacentInverse_tail_le (ν n) hP (p n) z hB₂ hn₂
      hβ₀ hRat₀.le hρ hSites i).1
    have h := memLp_and_eLpNorm_crossoverProdMk_le (ν n) hTwo _ _ (hΔ (p n i)).1 (hΔ i).1
    have hPΔ : eLpNorm (U₂ i-W₂ i) 2 (ν n)≤ENNReal.ofReal (2*V*err n) := by
      refine h.2.trans ((add_le_add (hΔ _).2 (hΔ _).2).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    exact integrable_and_integral_abs_crossoverScore_sub_le (ν n) F hF hm hD hLocal
      (U₂ i) (W₂ i) hM (by positivity : 0≤2*V) hPos hU.1 hW.1 h.1 hU.2 hW.2 hPΔ
  have h := integrable_and_integral_abs_crossoverScoreSum_sub_le (ν n) F U₂ W₂ (w n) hBound
  refine ⟨h.1,h.2.trans ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (|A|+1)*(J*err n) := mul_le_mul_of_nonneg_right hWn (mul_nonneg hJ hPos.le)
    _ = (|A|+1)*J*err n := by ring
    _ ≤ E K := hSmall

end NHBandPoisson
