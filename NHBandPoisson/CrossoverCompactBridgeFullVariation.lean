module

public import NHBandPoisson.CrossoverCompactBridgeTruncatedVariation
public import NHBandPoisson.CrossoverCompactBridgeStandardMoment
public import NHBandPoisson.CrossoverCompactNestedVariationMoments
public import NHBandPoisson.CrossoverPolynomialScoreMoment
public import NHBandPoisson.CrossoverApproximationInProbability

/-! The zero mean of the quartic inverse correction persists through
the full cyclic filter on the actual compact heat bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem integrable_and_integral_abs_crossoverProjectedDifference_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ℂ→L[ℝ]ℝ) (U V : Ω→ℂ) {C : ℝ} (hC : 0≤C)
    (hLp : MemLp (U-V) 1 μ) (hN : eLpNorm (U-V) 1 μ≤ENNReal.ofReal C) :
    Integrable (fun x ↦ F (U x)-F (V x)) μ ∧
      (∫ x,|F (U x)-F (V x)| ∂μ)≤‖F‖*C := by
  let Δ := U-V
  have hI : Integrable Δ μ := hLp.integrable le_rfl
  have hP : Integrable (fun x ↦ F (Δ x)) μ := F.integrable_comp hI
  have hNorm (x : Ω) : |F (Δ x)|≤‖F‖*‖Δ x‖ := F.le_opNorm _
  simp only [Δ,Pi.sub_apply,map_sub] at hP hNorm
  refine ⟨hP,(integral_mono hP.abs (hI.norm.const_mul _) hNorm).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg F)
  have hLp₁ : MemLp (U-V) ((1:ℕ):ℝ≥0∞) μ := by simpa only [Nat.cast_one] using hLp
  have hN₁ : eLpNorm (U-V) ((1:ℕ):ℝ≥0∞) μ≤ENNReal.ofReal C := by
    simpa only [Nat.cast_one] using hN
  have h := integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by decide : 0<(1:ℕ)) hC hLp₁ hN₁
  simpa only [pow_one] using h

theorem exists_eventually_memLp_crossoverCompactBridge_standardizedMatrix_le
    (k : ℕ) {T : ℝ} (hT : 0<T) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G[k]→M[k]) (hζ : Measurable ζ) (p : ℕ) {C : ℝ} (hC : 0≤C)
    (hMom : ∀ t : ℝ,0<t → t≤1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,∀ i : Fin (l n+1),
      let ν := ginibreSpectralHeatBridge k (t n) (l n)
      let z (x : Fin (l n+1)→G[k]) :=
        crossoverCompactFrobeniusCoordinates k (crossoverCompactStandardizedLog ζ (t n) (x i))
      MemLp z (p:ℝ≥0∞) ν ∧ eLpNorm z (p:ℝ≥0∞) ν≤ENNReal.ofReal B := by
  obtain ⟨B,hB,hMarginal⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ p hC hMom
  let D := (k:ℝ)^2
  have hD : 0≤D := by dsimp only [D]; positivity
  refine ⟨D*B,mul_nonneg hD hB,?_⟩
  filter_upwards [hMarginal] with n hn i
  let ν := ginibreSpectralHeatBridge k (t n) (l n)
  let y (x : Fin (l n+1)→G[k]) := crossoverCompactStandardizedLog ζ (t n) (x i)
  let z := crossoverCompactFrobeniusCoordinates k ∘ y
  have hY := (hn i).1.aestronglyMeasurable
  have hZ : AEStronglyMeasurable z ν :=
    (crossoverCompactFrobeniusCoordinates k).continuous.comp_aestronglyMeasurable hY
  have hBound (x : Fin (l n+1)→G[k]) : ‖z x‖≤D*‖y x‖ :=
    norm_crossoverCompactFrobeniusCoordinates_le (y x)
  have hNorm := eLpNorm_mono_real (p:=(p:ℝ≥0∞)) hZ hBound
  change eLpNorm z (p:ℝ≥0∞) ν≤eLpNorm (D • (fun x ↦ ‖y x‖)) (p:ℝ≥0∞) ν at hNorm
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hD,eLpNorm_norm _ hY] at hNorm
  have hN := hNorm.trans ((mul_le_mul' le_rfl (hn i).2).trans_eq (ENNReal.ofReal_mul hD).symm)
  exact ⟨hN.trans_lt ENNReal.ofReal_lt_top,hN⟩

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_fullVariation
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
      ∀ {a b : ℝ},1/2≤b → |-a/b|<1 → ∀ (F : ℂ→L[ℝ]ℝ),
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let p n : Fin (l n+1)→Fin (l n+1) := (finRotate (l n+1)).symm
      let z n := crossoverCompactFrobeniusCoordinates k ∘ crossoverCompactStandardizedLog ζ (t n)
      let Z n (x : Fin (l n+1)→G[k]) :=
        w n*∑ i,F (crossoverCompactNestedVariation (p n) a b (l n+1) (z n ∘ x) i)
      ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e < |Z n x| }) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,hTruncated⟩ :=
    exists_tendsto_measureReal_crossoverCompactBridge_truncatedVariation
      k hk hδ hs hT l t w ht ht₀ hTime hl hScale hSmall
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hNorm,hMom,?_⟩
  intro a b hb hRat F ν p z Z e he
  let r := (|-a/b|+1)/2
  have hr₀ : 0<r := by dsimp only [r]; positivity
  have hr : r<1 := by dsimp only [r]; linarith
  have hRat' : |-a/b|≤r := by dsimp only [r]; linarith
  let Y (K n : ℕ) (x : Fin (l n+1)→G[k]) :=
    w n*∑ i,F (crossoverCompactNestedVariationTake (p n) (-a/b) b⁻¹ (K+1) (z n ∘ x) i)
  have hY (K : ℕ) (d : ℝ) (hd : 0<d) :
      Tendsto (fun n ↦ (ν n).real {x | d < |Y K n x-(0:ℝ)| }) atTop (𝓝 0) := by
    simpa only [sub_zero,Y,z,p,ν,crossoverCompactNestedVariationTake,
      crossoverCompactTruncatedCyclicVariation,Function.comp_def] using
      hTruncated (-a/b) b⁻¹ (K+1) (Nat.succ_pos _) F d hd
  obtain ⟨C,hC,hMom₄⟩ := hMom 4 (by decide)
  obtain ⟨v,hv,hMarginal⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedMatrix_le
    k hT l t ht ht₀ hTime hl ζ hζ 4 hC.le hMom₄
  have hW : ∀ᶠ n in atTop,|w n| *(l n+1:ℝ)≤|A|+1 := by
    have h := hScale.abs.eventually_le_const (show |A| < |A|+1 by linarith)
    filter_upwards [h] with n hn
    rwa [abs_mul,abs_of_nonneg (by positivity : 0≤(l n+1:ℝ)),mul_comm] at hn
  let B := 2*v/(1-r)^2
  let A₀ := 2*B^2/(1-r)^2
  let D := 60*(k:ℝ)*A₀*B^2
  let E (K : ℕ) := (|A|+1)*‖F‖*D*r^(K+1)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hA₀ : 0≤A₀ := by dsimp only [A₀]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr).comp
      (tendsto_add_atTop_nat 1)).const_mul ((|A|+1)*‖F‖*D)
    simpa only [Function.comp_def,E,mul_zero] using h
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  suffices h : Tendsto (fun n ↦ (ν n).real {x | e < |Z n x-(0:ℝ)| }) atTop (𝓝 0) by
    simpa only [sub_zero] using h
  apply tendsto_measureReal_abs_of_meanApproximation ν Z Y (fun _ ↦ 0) E tendsto_const_nhds hE hY _ he
  intro K
  filter_upwards [hMarginal,hl.eventually_ge_atTop K,hW] with n hn hL₀ hw
  let a₁ (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    crossoverCompactNestedVariation (p n) a b (l n+1) (z n ∘ x) i
  let b₁ (i : Fin (l n+1)) (x : Fin (l n+1)→G[k]) :=
    crossoverCompactNestedVariationTake (p n) (-a/b) b⁻¹ (K+1) (z n ∘ x) i
  have hApprox (i : Fin (l n+1)) :=
    memLp_and_eLpNorm_crossoverCompactNestedVariation_tail_le (ν n) (p n) (fun j x ↦ z n (x j))
      hv hn hb hRat' hr (Nat.succ_pos _) (Nat.succ_le_succ hL₀) i
  have hDiff (i : Fin (l n+1)) :
      Integrable (fun x ↦ F (a₁ i x)-F (b₁ i x)) (ν n) ∧
      (∫ x,|F (a₁ i x)-F (b₁ i x)| ∂ν n)≤‖F‖*(D*r^(K+1)) :=
    integrable_and_integral_abs_crossoverProjectedDifference_le (ν n) F (a₁ i) (b₁ i)
      (mul_nonneg hD (pow_nonneg hr₀.le _)) (hApprox i).1 (hApprox i).2
  have h := integrable_and_integral_abs_crossoverScoreSum_sub_le (ν n) F a₁ b₁ (w n) hDiff
  refine ⟨h.1,h.2.trans ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  dsimp only [E]
  calc
    _ ≤ (|A|+1)*(‖F‖*(D*r^(K+1))) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

end NHBandPoisson
