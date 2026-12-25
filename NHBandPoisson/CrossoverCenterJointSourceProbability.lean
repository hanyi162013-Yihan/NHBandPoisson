module

public import NHBandPoisson.CrossoverCenterTrueAngularSource
public import NHBandPoisson.CrossoverCenterTruePositiveSource
public import NHBandPoisson.CrossoverCenterSourceWeight
public import NHBandPoisson.CrossoverCenterWishartTiltedTube

/-! The source multiplier converges under the joint positive, compact,
and independent determinant-tilted radial laws. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l] × (F[k] × F[k]) → ℝ)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "R[" k "," l "]" => J[l] → M[k]

theorem measurePreserving_crossoverForgetIndependent
    {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : Measure E) (ρ : Measure F) (ν : Measure G)
    [SFinite μ] [IsProbabilityMeasure ρ] [SFinite ν] :
    MeasurePreserving (fun z : (E × F) × G ↦ (z.1.1,z.2)) ((μ.prod ρ).prod ν) (μ.prod ν) := by
  refine ⟨(measurable_fst.comp measurable_fst).prodMk measurable_snd,?_⟩
  change ((μ.prod ρ).prod ν).map (Prod.map Prod.fst id) = _
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_fst_prod,
    measure_univ (μ:=ρ),one_smul,Measure.map_id]

private theorem norm_exp_neg_sub_le {a b : ℝ} (hb : 0 ≤ b) (h : |a-b| ≤ 1) :
    ‖(Real.exp (-a):ℂ) - (Real.exp (-b):ℂ)‖ ≤ 2 * |a-b| := by
  have hDiff : ‖((-a:ℝ):ℂ) - ((-b:ℝ):ℂ)‖ = |a-b| := by
    rw [← Complex.ofReal_sub,Complex.norm_real,show -a - -b = -(a-b) by ring,norm_neg,Real.norm_eq_abs]
  rw [Complex.ofReal_exp,Complex.ofReal_exp,show Complex.exp ((-a:ℝ):ℂ) - Complex.exp ((-b:ℝ):ℂ) =
      Complex.exp ((-b:ℝ):ℂ) *
        (Complex.exp (((-a:ℝ):ℂ) - ((-b:ℝ):ℂ)) - 1) by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one], norm_mul]
  have hb' : ‖Complex.exp ((-b:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp,Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans
    ((Complex.norm_exp_sub_one_le (hDiff.trans_le h)).trans_eq (congrArg (2*·) hDiff))

set_option maxHeartbeats 8500000 in
theorem tendsto_measure_crossoverCenterWishartOrdinarySource_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n)) [∀ n,SFinite (ν n)]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hMass : ∀ᶠ n in atTop, ν n univ ≤ C)
    (k : ℕ) (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop) (hW : ∀ n,0 < W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop) {τ : ℝ} (hτ : 0 < τ)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (a : U[k]) (Z : ∀ n,Ω n → V[k,l n]) (hZ : ∀ n,Measurable (Z n))
    (S : ℕ → ℝ) (hS₀ : ∀ n,0 ≤ S n) (hS : Tendsto S atTop (𝓝 0))
    (d : ℕ → F[k] → ℂ) (d₀ : F[k] → ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (A : ℕ → M[k]) (A₀ : M[k]) (hA : Tendsto A atTop (𝓝 A₀)) :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let νR n := crossoverCenterWishartRadialTilt k (l n) (W n)
    let μ n := (ν n).prod (Q n)
    let σ n := ((ν n).prod (νR n)).prod (Q n)
    let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
    let P n (ω : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n ω)
    let X n := crossoverClosedTangentStatePath (k+1) (l n)
    (∀ e > (0:ℝ≥0∞), ∃ K : Set P[k], IsCompact K ∧
      ∀ᶠ n in atTop,ν n {ω | P n ω ∉ K} ≤ e) →
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n × X[k,l n] ↦ Z n z.1)
      (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0) →
    (∀ᶠ n in atTop, σ n univ ≤ C) ∧
    ∀ ε > 0, Tendsto (fun n ↦ σ n {z |
      ε < ‖crossoverCenterOrdinaryAngularFactor (d n) ((l n+1:ℝ)*W n) (W n-(k+1)) z.1.2
        (ginibreClosedHeightReadout a (γ n z.1.1)) *
        (Real.exp (-crossoverSourcePositiveFiniteCost (W n) (A n) z.2):ℂ) -
        crossoverCenterSourceContinuumWeight a d₀ A₀ (X n z.2,P n z.1.1)‖}) atTop (𝓝 0) := by
  intro Q νR μ σ γ P X hTight hChart
  let : ∀ n, IsProbabilityMeasure (νR n) := fun n ↦ isProbabilityMeasure_crossoverCenterWishartRadialTilt k (l n) (W n)
  let : ∀ n, IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hQ (n : ℕ) : Q n univ ≤ 1 := ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _
  let Ξ n := (Ω n × R[k,l n]) × X[k,l n]
  let π n (z : Ξ n) : Ω n × X[k,l n] := (z.1.1,z.2)
  have hπ (n : ℕ) : MeasurePreserving (π n) (σ n) (μ n) :=
    measurePreserving_crossoverForgetIndependent (ν n) (νR n) (Q n)
  have hMass' : ∀ᶠ n in atTop, σ n univ ≤ C := by
    filter_upwards [hMass] with n h
    change (((ν n).prod (νR n)).prod (Q n)) univ ≤ _
    rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,
      measure_univ (μ:=νR n),mul_one]
    exact (mul_le_mul' h (hQ n)).trans_eq (mul_one _)
  refine ⟨hMass',?_⟩
  have hTight' : ∀ e > (0:ℝ≥0∞), ∃ K : Set P[k], IsCompact K ∧
      ∀ᶠ n in atTop, σ n {z | P n z.1.1 ∉ K} ≤ e := by
    intro e he
    obtain ⟨K,hK,hT⟩ := hTight e he
    refine ⟨K,hK,?_⟩
    filter_upwards [hT] with n hn
    have hEq : {z : Ξ n | P n z.1.1 ∉ K} = ({ω | P n ω ∉ K} ×ˢ univ) ×ˢ univ := by
      ext z
      change P n z.1.1 ∉ K ↔ ((P n z.1.1 ∉ K ∧ True) ∧ True)
      simp only [and_true]
    rw [hEq,show σ n=((ν n).prod (νR n)).prod (Q n) from rfl,Measure.prod_prod,Measure.prod_prod,
      measure_univ (μ:=νR n),mul_one]
    exact (mul_le_mul' hn (hQ n)).trans_eq (mul_one _)
  let H n := crossoverCenterPhysicalChartComplement
    (fun z : Ω n × X[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n)
  have hH (n : ℕ) : MeasurableSet (H n) :=
    measurableSet_crossoverCenterPhysicalChartComplement ((hZ n).comp measurable_fst)
      (measurable_ginibreFrameQuadraticReadout.comp measurable_snd) _
  have hChart' : Tendsto (fun n ↦ σ n ((π n) ⁻¹' H n)) atTop (𝓝 0) :=
    hChart.congr fun n ↦ ((hπ n).measure_preimage (hH n).nullMeasurableSet).symm
  obtain ⟨_,T,hT₀,hT,hRad⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWidth hTime
  let B n := (ginibreScalarWishartTube (k:=k) (l:=l n) (T n))ᶜ
  have hRad' : Tendsto (fun n ↦ σ n ((univ ×ˢ B n) ×ˢ univ)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hRad
    simp only [Function.comp_def,mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMass] with n hn
    rw [show σ n=((ν n).prod (νR n)).prod (Q n) from rfl,Measure.prod_prod,Measure.prod_prod]
    exact (mul_le_mul' (mul_le_mul' hn le_rfl) (hQ n)).trans_eq (mul_one _)
  let m := Real.exp 1 + 2
  let s n := max (m*S n) (T n)
  have hs : Tendsto s atTop (𝓝 0) := by simpa only [s,mul_zero,max_self] using (hS.const_mul m).max hT
  have hSmall : Tendsto (fun n ↦ σ n {z : Ξ n | ginibreOrderedFinProduct (γ n z.1.1) ≠ 1 ∨
      ∃ i, s n < ‖(γ n z.1.1 i).val-1‖ ∨ s n < ‖z.1.2 i-1‖}) atTop (𝓝 0) := by
    have h := hChart'.add hRad'
    simp only [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hS.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn
    refine (measure_mono ?_).trans (measure_union_le ((π n) ⁻¹' H n) _)
    intro z hz
    contrapose! hz
    have hZ₀ (i : J[l n]) : ‖ginibreCyclicCoordinateMatrix (Z n z.1.1) i‖ ≤ S n :=
      le_of_not_gt fun h ↦ hz (Or.inl (Or.inr ⟨i,Or.inl h⟩))
    refine fun h ↦ h.elim (fun h ↦ hz (Or.inl (Or.inl h))) ?_
    rintro ⟨i,hi|hi⟩
    · have hNorm : ‖(γ n z.1.1 i).val-1‖ ≤ m*S n := by
        let E := ginibreCyclicCoordinateMatrix (Z n z.1.1) i
        have hE : ‖Complex.I • E‖ = ‖E‖ := by rw [norm_smul,Complex.norm_I,one_mul]
        change ‖ginibreMatrixExponential (Complex.I • E)-1‖ ≤ _
        refine (norm_ginibreMatrixExponential_sub_one_le_l2 (Complex.I • E)
          (hE.trans_le ((hZ₀ i).trans hn))).trans ?_
        rw [hE]
        exact mul_le_mul_of_nonneg_left (hZ₀ i) (by positivity)
      exact (not_lt_of_ge (hNorm.trans (le_max_left _ _))) hi
    · apply hz
      exact Or.inr ⟨⟨mem_univ _,by
        change ¬ ∀ i, ‖z.1.2 i-1‖ ≤ T n
        exact fun h ↦ (not_lt_of_ge ((h i).trans (le_max_right _ _))) hi⟩,mem_univ _⟩
  let N n := (l n+1:ℝ)*W n
  let q n := W n-(k+1)
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono ?_ hWidth
    intro n
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) (l n)])
  have hw : ∀ n, 0 < (W n:ℝ) := fun n ↦ Nat.cast_pos.mpr (hW n)
  have hScale : Tendsto (fun n ↦ (q n:ℝ)*((l n+1:ℕ):ℝ)/N n) atTop (𝓝 1) := by
    have hOne : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hOne.sub ((tendsto_inv_atTop_zero.comp hWidth).const_mul (k+1:ℝ))
    simp only [mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hWidth.eventually_ge_atTop (k+1:ℝ)] with n hn
    have hWk : k+1 ≤ W n := by exact_mod_cast hn
    change 1 - (k+1:ℝ)*(W n:ℝ)⁻¹ = _
    simp only [q,N,Nat.cast_sub hWk,Nat.cast_add,Nat.cast_one]
    field_simp [(hw n).ne',show (l n:ℝ)+1 ≠ 0 by positivity]
  have hAng := tendsto_measure_crossoverCenterOrdinaryAngularFactor_sub σ k l q N hL hN hScale a d d₀ hd
    (fun n (z : Ξ n) ↦ γ n z.1.1) (fun _ z ↦ z.1.2) s hs hTight' hSmall
  have hPos := tendsto_measure_crossoverCenterTruePositiveCost_sub ν hC hMass k l W hL hW hWidth hτ hTime
    Z S hS A A₀ hA hChart
  have hPos' (e : ℝ) (he : 0 < e) : Tendsto (fun n ↦ σ n {z : Ξ n |
      e < |crossoverSourcePositiveFiniteCost (W n) (A n) z.2-crossoverSourcePositiveContinuumCost A₀ (X n z.2)|})
      atTop (𝓝 0) := by
    refine (hPos e he).congr fun n ↦ ?_
    have hM : MeasurableSet {z : Ω n × X[k,l n] |
        e < |crossoverSourcePositiveFiniteCost (W n) (A n) z.2 -
          crossoverSourcePositiveContinuumCost A₀ (X n z.2)|} := by
      have h₁ := (measurable_crossoverSourcePositiveFiniteCost (l:=l n) (W n) (A n)).comp
        (measurable_snd : Measurable (Prod.snd : Ω n × X[k,l n] → X[k,l n]))
      have h₂ : Measurable (fun z : Ω n × X[k,l n] ↦ crossoverSourcePositiveContinuumCost A₀ (X n z.2)) :=
        (continuous_crossoverSourcePositiveContinuumCost A₀).measurable.comp
          ((measurable_crossoverClosedTangentStatePath (k+1) (l n)).comp
            (measurable_snd : Measurable (Prod.snd : Ω n × X[k,l n] → X[k,l n])))
      simpa only [Real.norm_eq_abs,Pi.sub_apply,Function.comp_apply] using (measurableSet_lt
        (measurable_const : Measurable (fun _ : Ω n × X[k,l n] ↦ e)) (h₁.sub h₂).norm)
    exact ((hπ n).measure_preimage hM.nullMeasurableSet).symm
  intro ε hε
  let B₀ := crossoverCenterSourceWeightRadius d₀
  let e := min 1 (ε/(4*B₀))
  have hB₀ : 0 < B₀ := crossoverCenterSourceWeightRadius_pos _
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have hAng' := hAng (ε/2) (half_pos hε)
  have hPos'' := hPos' e he
  have h := hAng'.add hPos''
  simp only [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro z hz
      by_contra hOut
      let u := crossoverCenterOrdinaryAngularFactor (d n) (N n) (q n) z.1.2
        (ginibreClosedHeightReadout a (γ n z.1.1))
      let v := Complex.exp (crossoverCenterAngularContinuumAction a d₀ (P n z.1.1))
      let p := crossoverSourcePositiveFiniteCost (W n) (A n) z.2
      let r := crossoverSourcePositiveContinuumCost A₀ (X n z.2)
      have hU : ‖u-v‖ ≤ ε/2 := le_of_not_gt fun h ↦ hOut (Or.inl h)
      have hP : |p-r| ≤ e := le_of_not_gt fun h ↦ hOut (Or.inr h)
      have hV : ‖v‖ ≤ B₀ := norm_exp_crossoverCenterAngularContinuumAction_le _ _ _
        (norm_crossoverCenterAnchoredAngularPath_interpolated_le a (γ n z.1.1))
      have hR : 0 ≤ r := crossoverSourcePositiveContinuumCost_nonneg _ _
      have hp : 0 ≤ p := crossoverSourcePositiveFiniteCost_nonneg (hw n).le _ _
      have hExp : ‖(Real.exp (-p):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
        exact neg_nonpos.mpr hp
      have hCont : crossoverCenterSourceContinuumWeight a d₀ A₀ (X n z.2,P n z.1.1) =
          v*(Real.exp (-r):ℂ) := by
        rw [Complex.ofReal_exp,← Complex.exp_add]
        change Complex.exp (_ - (r:ℂ)) = Complex.exp (_ + ((-r:ℝ):ℂ))
        rw [Complex.ofReal_neg,sub_eq_add_neg]
      change ε < ‖u*(Real.exp (-p):ℂ) - _‖ at hz
      rw [hCont,show u*(Real.exp (-p):ℂ)-v*(Real.exp (-r):ℂ) =
          (u-v)*(Real.exp (-p):ℂ)+v*((Real.exp (-p):ℂ)-(Real.exp (-r):ℂ)) by ring] at hz
      apply (not_lt_of_ge ?_) hz
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have h₂ := norm_exp_neg_sub_le hR (hP.trans (min_le_left _ _))
      calc
        _ ≤ (ε/2)*1+B₀*(2*(ε/(4*B₀))) := by
          refine add_le_add (mul_le_mul hU hExp (norm_nonneg _) (by positivity)) ?_
          exact mul_le_mul hV (h₂.trans (by gcongr; exact hP.trans (min_le_right _ _)))
            (norm_nonneg _) hB₀.le
        _ = _ := by field_simp [hB₀.ne']; ring)

end NHBandPoisson
