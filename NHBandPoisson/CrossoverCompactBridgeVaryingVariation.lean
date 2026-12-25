module

public import NHBandPoisson.CrossoverCompactBridgeFullVariation
public import NHBandPoisson.CrossoverCompactNestedVariationStability

/-! The quartic inverse correction continues to vanish as the bulk
parameter and hence the filter coefficients vary. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 8000000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_varyingVariation
    (k : ℕ) (hk : 0<k) {δ s T A : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t w : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*w n) atTop (𝓝 A))
    (hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(w n)^2) atTop (𝓝 0)) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (a b : ℕ→ℝ) {a₀ b₀ : ℝ},Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) →
        (∀ᶠ n in atTop,1/2≤b n) → 1/2≤b₀ → |-a₀/b₀|<1 → ∀ (F : ℂ→L[ℝ]ℝ),
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let p n : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
      let z n := crossoverCompactFrobeniusCoordinates k ∘ crossoverCompactStandardizedLog ζ (t n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        w n*∑ i,F (crossoverCompactNestedVariation (p n) (a n) (b n) (l n+1) (z n ∘ x) i)
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hFixed⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_fullVariation
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro a b a₀ b₀ ha hb hβ hb₀ hRatio F ν p z Z e he
  let Y n (x : Fin (l n+1)→G[k]) :=
    w n*∑ i,F (crossoverCompactNestedVariation (p n) a₀ b₀ (l n+1) (z n ∘ x) i)
  have hY (d : ℝ) (hd : 0<d) :
      Tendsto (fun n ↦ (ν n).real {x | d < |Y n x-(0:ℝ)| }) atTop (𝓝 0) := by
    simpa only [sub_zero,Y] using hFixed hb₀ hRatio F d hd
  let r := (|-a₀/b₀|+1)/2
  have hr : r<1 := by dsimp only [r]; linarith
  have hRat₀ : |-a₀/b₀|<r := by dsimp only [r]; linarith
  have hRat : ∀ᶠ n in atTop,|-a n/b n|≤r :=
    ((ha.neg.div hb (by linarith)).abs.eventually_lt_const hRat₀).mono fun _ h ↦ h.le
  obtain ⟨M,hM,hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨v,hv,hMarginal⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedMatrix_le
    k hT l t ht ht₀ hTime hl ζ hζ 4 hM.le hMom₄
  let C := 2/(1-r)^2
  let B := 2*v/(1-r)^2
  let A₀ := 2*B^2/(1-r)^2
  let D := 30*(k:ℝ)*C*A₀*B^2
  let d n := |a₀-a n|+|b₀-b n|
  have hD : 0≤D := by dsimp only [D,C,A₀,B]; positivity
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,sub_self,abs_zero,add_zero] using (ha.const_sub a₀).abs.add (hb.const_sub b₀).abs
  have hW : ∀ᶠ n in atTop,|w n| *(l n+1:ℝ)≤|A|+1 := by
    have h := hScale.abs.eventually_le_const (show |A| < |A|+1 by linarith)
    filter_upwards [h] with n hn
    rwa [abs_mul,abs_of_nonneg (by positivity : 0≤(l n+1:ℝ)),mul_comm] at hn
  let E (K : ℕ) := (1/2:ℝ)^K
  have hE : Tendsto E atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  suffices h : Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-(0:ℝ)| }) atTop (𝓝 0) by
    simpa only [sub_zero] using h
  apply tendsto_measureReal_abs_of_meanApproximation ν Z (fun _ ↦ Y) (fun _ ↦ 0) E
    tendsto_const_nhds hE (fun _ b hb ↦ hY b hb) _ he
  intro K
  have hSmall' : ∀ᶠ n in atTop,(|A|+1)*‖F‖*D*d n≤E K := by
    have h := hd.const_mul ((|A|+1)*‖F‖*D)
    rw [mul_zero] at h
    exact h.eventually_le_const (by dsimp only [E]; positivity)
  filter_upwards [hMarginal,hRat,hβ,hW,hSmall'] with n hn hRatn hβn hw hSmall'
  let a₁ (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    crossoverCompactNestedVariation (p n) (a n) (b n) (l n+1) (z n ∘ x) i
  let b₁ (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    crossoverCompactNestedVariation (p n) a₀ b₀ (l n+1) (z n ∘ x) i
  have hApprox (i : Fin (l n+1)) :=
    memLp_and_eLpNorm_crossoverCompactNestedVariation_parameter_sub_le (ν n) (p n) (fun j x ↦ z n (x j))
      hv hn hβn hb₀ hRatn hRat₀.le hr (Nat.succ_pos _) (ginibreFinRotateSymm_iterate_cycle (l n)) i
  have hDiff (i : Fin (l n+1)) :
      Integrable (fun x ↦ F (a₁ i x)-F (b₁ i x)) (ν n) ∧
      (∫ x,|F (a₁ i x)-F (b₁ i x)| ∂ν n)≤‖F‖*(D*d n) :=
    integrable_and_integral_abs_crossoverProjectedDifference_le (ν n) F (a₁ i) (b₁ i)
      (mul_nonneg hD (by dsimp only [d]; positivity)) (hApprox i).1 (hApprox i).2
  have h := integrable_and_integral_abs_crossoverScoreSum_sub_le (ν n) F a₁ b₁ (w n) hDiff
  refine ⟨h.1,h.2.trans ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ (|A|+1)*(‖F‖*(D*d n)) := mul_le_mul_of_nonneg_right hw (by dsimp only [d]; positivity)
    _ = (|A|+1)*‖F‖*D*d n := by ring
    _ ≤ E K := hSmall'

end NHBandPoisson
