module

public import NHBandPoisson.CrossoverCenterPhysicalDeterminantProbability
public import NHBandPoisson.CrossoverCenterPhysicalChartComplement
public import NHBandPoisson.CrossoverTrueFrameHeightTight

/-! Under the true positive law the bounded tubes exhaust the joint
mass. The physical determinant can then replace the sampled one in
probability whenever the radial readout is uniformly close to identity. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "U[" k "]" => ComplexUnitary (F[k])
local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)

set_option maxHeartbeats 5550000 in
theorem exists_eventually_crossoverCenterTruePhysicalTube
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)]
    {B : ℝ≥0∞} (hB : B≠⊤) (hMass : ∀ᶠ n in atTop,ν n univ≤B)
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (Z : ∀ n,Ω n→V[k,l n])
    (R : ∀ n,Ω n×X[k,l n]→J[l n]→M[k])
    (S T : ℕ→ℝ) (hS : Tendsto S atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 0))
    (hS₀ : ∀ n,0≤S n) (hT₀ : ∀ n,0≤T n) :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let μ n := (ν n).prod (Q n)
    let x n (z : Ω n×X[k,l n]) := z.2
    let γ n (z : Ω n×X[k,l n]) := crossoverCompactDecodedChartIncrements (Z n z.1)
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n×X[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ μ n {z | ∃ i,T n<‖R n z i-1‖}) atTop (𝓝 0) →
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ (∀ n,0≤s n) ∧
      ∀ d>0, ∃ K≥0, ∀ᶠ n in atTop,
        μ n {z | ¬ (ginibreOrderedFinProduct (γ n z)=1 ∧
          (∀ i,‖ginibreFramePhysicalPrefix (x n z) i‖≤K ∧ ‖(ginibreFramePhysicalPrefix (x n z) i)⁻¹‖≤K) ∧
          (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n z) i)≤s n ∧
            ‖R n z i-1‖≤s n ∧ ‖(γ n z i).val-1‖≤s n))}≤ENNReal.ofReal d := by
  intro Q μ x γ hChart hRad
  let C := Real.exp 1+2
  let s n := max (C*S n) (T n)
  have hC : 1≤C := by unfold C; linarith only [Real.exp_nonneg 1]
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s,mul_zero,max_self] using (hS.const_mul C).max hT
  have hs₀ (n : ℕ) : 0≤s n := (hT₀ n).trans (le_max_right _ _)
  let : ∀ n,IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  refine ⟨s,hs,hs₀,?_⟩
  intro d hd
  let p := d/(3*(B.toReal+1))
  have hp : 0<p := div_pos hd (by positivity)
  have hThird : 0<d/3 := by positivity
  have hBudget : B*ENNReal.ofReal p≤ENNReal.ofReal (d/3) := by
    rw [← ENNReal.ofReal_toReal hB,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      B.toReal*p≤(B.toReal+1)*p := mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ = d/3 := by unfold p; field_simp
  obtain ⟨K,hK,hTail⟩ := exists_trueFrame_physicalPrefix_and_inverse_height_tube
    k (fun _ ↦ 0) (δ:=1) (q₀:=0) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by simp) tendsto_const_nhds l W hl hW hWidth hτ hTime hp
  refine ⟨K,hK.le,?_⟩
  have hSmall := hS.eventually_le_const (by norm_num : (0:ℝ)<1)
  have hCh := ENNReal.tendsto_nhds_zero.1 hChart (ENNReal.ofReal (d/3)) (ENNReal.ofReal_pos.mpr hThird)
  have hRa := ENNReal.tendsto_nhds_zero.1 hRad (ENNReal.ofReal (d/3)) (ENNReal.ofReal_pos.mpr hThird)
  filter_upwards [hMass,hTail,hSmall,hCh,hRa] with n hMn hTn hSn hCn hRn
  let A₀ : Set (Ω n×X[k,l n]) := crossoverCenterPhysicalChartComplement
    (fun z ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n)
  let A₁ : Set (X[k,l n]) := {z | ∃ i,K<max ‖ginibreFramePhysicalPrefix z i‖ ‖(ginibreFramePhysicalPrefix z i)⁻¹‖}
  let A₂ : Set (Ω n×X[k,l n]) := {z | ∃ i,T n<‖R n z i-1‖}
  let H : Set (Ω n×X[k,l n]) := {z | ginibreOrderedFinProduct (γ n z)=1 ∧
      (∀ i,‖ginibreFramePhysicalPrefix (x n z) i‖≤K ∧ ‖(ginibreFramePhysicalPrefix (x n z) i)⁻¹‖≤K) ∧
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n z) i)≤s n ∧
        ‖R n z i-1‖≤s n ∧ ‖(γ n z i).val-1‖≤s n)}
  have hIncl : Hᶜ⊆(A₀∪(univ×ˢA₁))∪A₂ := by
    intro z hz
    by_contra hOut
    apply hz
    have hc : ginibreOrderedFinProduct (γ n z)=1 :=
      by_contra fun h ↦ hOut (Or.inl (Or.inl (Or.inl h)))
    have hH (i : J[l n]) : max ‖ginibreFramePhysicalPrefix (x n z) i‖
        ‖(ginibreFramePhysicalPrefix (x n z) i)⁻¹‖≤K :=
      le_of_not_gt fun h ↦ hOut (Or.inl (Or.inr ⟨mem_univ _,⟨i,h⟩⟩))
    refine ⟨hc,fun i ↦ max_le_iff.mp (hH i),?_⟩
    intro i
    have hX : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n z) i)≤S n :=
      le_of_not_gt fun h ↦ hOut (Or.inl (Or.inl (Or.inr ⟨i,Or.inr h⟩)))
    have hY : ‖ginibreCyclicCoordinateMatrix (Z n z.1) i‖≤S n :=
      le_of_not_gt fun h ↦ hOut (Or.inl (Or.inl (Or.inr ⟨i,Or.inl h⟩)))
    have hS' : S n≤s n := ((show S n≤C*S n from (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hC (hS₀ n)))).trans (le_max_left _ _)
    have hR : ‖R n z i-1‖≤T n := le_of_not_gt fun h ↦ hOut (Or.inr ⟨i,h⟩)
    refine ⟨hX.trans hS',hR.trans (le_max_right _ _),?_⟩
    let Y := ginibreCyclicCoordinateMatrix (Z n z.1) i
    change ‖ginibreMatrixExponential (Complex.I • Y)-1‖≤s n
    have hY' : ‖Complex.I • Y‖=‖Y‖ := by rw [norm_smul,Complex.norm_I,one_mul]
    refine (norm_ginibreMatrixExponential_sub_one_le_l2 (Complex.I • Y) (hY'.trans_le (hY.trans hSn))).trans ?_
    rw [hY']
    exact (mul_le_mul_of_nonneg_left hY (zero_le_one.trans hC)).trans (le_max_left _ _)
  change μ n Hᶜ≤_
  refine (measure_mono hIncl).trans ((measure_union_le _ _).trans ?_)
  have hProd : μ n (univ×ˢA₁)≤ENNReal.ofReal (d/3) := by
    rw [show μ n=(ν n).prod (Q n) from rfl,Measure.prod_prod]
    exact (mul_le_mul' hMn hTn).trans hBudget
  calc
    _ ≤ (μ n A₀+μ n (univ×ˢA₁))+μ n A₂ := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ENNReal.ofReal (d/3)+ENNReal.ofReal (d/3)+ENNReal.ofReal (d/3) :=
      add_le_add (add_le_add hCn hProd) hRn
    _ = _ := by rw [← ENNReal.ofReal_add hThird.le hThird.le,
      ← ENNReal.ofReal_add (add_nonneg hThird.le hThird.le) hThird.le]; congr 1 <;> ring


set_option maxHeartbeats 5550000 in
theorem tendsto_measure_crossoverCenterTruePhysicalDeterminant_sub_sampled
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n)) [∀ n,SFinite (ν n)]
    {B : ℝ≥0∞} (hB : B≠⊤) (hMass : ∀ᶠ n in atTop,ν n univ≤B)
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (u₀ : U[k]) (D A : M[k]) (Z : ∀ n,Ω n→V[k,l n])
    (R : ∀ n,Ω n×X[k,l n]→J[l n]→M[k])
    (S T : ℕ→ℝ) (hS : Tendsto S atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 0))
    (hS₀ : ∀ n,0≤S n) (hT₀ : ∀ n,0≤T n) :
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let μ n := (ν n).prod (Q n)
    let x n (z : Ω n×X[k,l n]) := z.2
    let γ n (z : Ω n×X[k,l n]) := crossoverCompactDecodedChartIncrements (Z n z.1)
    Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
      (fun z : Ω n×X[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0) →
    Tendsto (fun n ↦ μ n {z | ∃ i,T n<‖R n z i-1‖}) atTop (𝓝 0) →
    ∀ ε>0,Tendsto (fun n ↦ μ n {z |
      ε<‖crossoverCenterPhysicalBorderDeterminant (x n z) (ginibreClosedHeightReadout u₀ (γ n z))
        (R n z) (W n) D A-crossoverCenterPhysicalSampledDeterminant (x n z) u₀ (γ n z) (W n) D A‖})
      atTop (𝓝 0) := by
  intro Q μ x γ hChart hRad ε hε
  obtain ⟨s,hs,hs₀,hTube⟩ := exists_eventually_crossoverCenterTruePhysicalTube
    ν hB hMass k l W hl hW hWidth hτ hTime Z R S T hS hT hS₀ hT₀ hChart hRad
  exact tendsto_measure_crossoverCenterPhysicalBorderDeterminant_sub_sampled μ l hl hSize
    (fun n ↦ (W n:ℝ)) (fun n ↦ by exact_mod_cast hW n) hWidth hTime u₀ D A x γ R s hs hs₀ hTube ε hε

end NHBandPoisson
