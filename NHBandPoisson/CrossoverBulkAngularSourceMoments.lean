module

public import NHBandPoisson.CrossoverSourceCompactRadialEnvelope
public import NHBandPoisson.CrossoverShiftedSchurAngularWeight
public import NHBandPoisson.CrossoverCenterAngularChartEnergy

/-! On the closed, small decoded angular chart the actual translated
radial exponential has moments bounded uniformly in the starting unitary. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 6800000 in
theorem exists_eventually_lintegral_crossoverBulkAngularAbsoluteExponent_pow_le_movingOffsets
    (hk : 0<k) (d : ℕ→F→ℂ) (hd : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {V₀ : ℝ} (hV₀ : 0≤V₀) (hDn : ∀ᶠ n in atTop,‖d n‖≤V₀) (j : ℕ) (hj : 0<j)
    (l : ℕ→ℕ) (hL : ∀ᶠ n in atTop,3≤l n+1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hRank : ∀ᶠ n in atTop,(k:ℝ)≤W n)
    {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤K)
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    (Z : ∀ n,Ω n→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (w : ∀ n,Ω n→ℝ≥0∞) (hw : ∀ n,Measurable (w n))
    {B : ℝ≥0∞} (hB : B≠⊤) (hW₂ : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤B) :
    let ξ n (x : Ω n) (i : J[l n]) := ginibreCyclicCoordinateMatrix (Z n x) i
    let γ n (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
    let energy n (x : Ω n) := ∑ i,ginibreMatrixOperatorNorm (ξ n x i)^2
    (∀ A≥(0:ℝ),∃ E : ℝ≥0∞,E≠⊤ ∧
      ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp (A*energy n x)) ∂ν n)≤E) →
    ∃ ε>0,∃ C : ℝ≥0∞,C≠⊤ ∧
      ∀ (D : ∀ n,Set (Ω n)), (∀ n,MeasurableSet (D n)) →
      (∀ n x,x∈D n → ginibreOrderedFinProduct (γ n x)=1 ∧
        ∀ i,ginibreMatrixOperatorNorm (ξ n x i)≤ε) →
      ∀ᶠ n in atTop,∀ u₀ : U,
      let A (x : Ω n) := (D n).indicator (fun y ↦ Real.exp ‖crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
          (fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n y) 0 i.val)‖) x
      (∫⁻ x,ENNReal.ofReal (‖A x‖^j) ∂(ν n).withDensity (w n))≤C := by
  intro ξ γ energy hMom
  obtain ⟨ε,P,hε,hP,hEnv⟩ := exists_norm_crossoverSourceCompactRadialExponent_le_anchored_uniform hk zero_le_one hK hV₀
  let a₀ := (j:ℝ)*P
  have ha₀ : 0≤a₀ := by unfold a₀; positivity
  obtain ⟨E,hE,hEM⟩ := hMom (2*a₀) (by positivity)
  let C := ENNReal.ofReal (Real.exp a₀)*(B+E)
  have hC : C≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hB,hE⟩)
  refine ⟨ε,hε,C,hC,?_⟩
  intro D hD hChart
  filter_upwards [hL,hRank,hScale,ha,hW₂,hEM,hDn] with n hLn hRn hs han hwn hEn hDn
  intro u₀ A
  let e (x : Ω n) := ENNReal.ofReal (Real.exp (a₀*energy n x))
  have hγ : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hξ (i : J[l n]) : Measurable (fun x ↦ ξ n x i) :=
    (measurable_pi_apply i).comp (measurable_crossoverCenterAngularChartMatrix (hZ n))
  have hNorm : Measurable (ginibreMatrixOperatorNorm : M→ℝ) :=
    (show Continuous (ginibreMatrixOperatorNorm : M→ℝ) from continuous_norm).measurable
  have hEnergy : Measurable (energy n) := Finset.measurable_sum _ (fun i _ ↦
    (hNorm.comp (hξ i)).pow_const 2)
  have he : Measurable e := (hEnergy.const_mul a₀).exp.ennreal_ofReal
  have hU : Measurable (fun x : Ω n ↦ fun i : J[l n] ↦
      u₀*ginibreGroupIntervalProduct (γ n x) 0 i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul
      ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp hγ)
  have hA : Measurable A :=
    (((measurable_crossoverSchurShiftedRadialExponent _ _ _).comp hU).norm.exp).indicator (hD n)
  have hPoint x : ENNReal.ofReal (‖A x‖^j)≤ENNReal.ofReal (Real.exp a₀)*e x := by
    by_cases hx : x∈D n
    · have hN := hEnv (d n) hDn (hd n) u₀ (l n) hLn (a n) han (ξ n x)
        (isHermitian_ginibreCyclicCoordinateMatrix (Z n x)) (hChart n x hx).2
        (hChart n x hx).1 (W n) (hW n) hRn hs
      unfold A e crossoverSchurShiftedRadialExponent
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x),
        indicator_of_mem hx,← Real.exp_nat_mul,← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg j)
      exact h.trans_eq (by unfold a₀ energy; ring)
    · unfold A
      rw [indicator_of_notMem hx,norm_zero,zero_pow hj.ne',ENNReal.ofReal_zero]
      exact zero_le
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw n) (hA.norm.pow_const j).ennreal_ofReal]
  have hProd x : w n x*ENNReal.ofReal (‖A x‖^j)≤
      ENNReal.ofReal (Real.exp a₀)*((w n x)^2+(e x)^2) := by
    refine (mul_le_mul' le_rfl (hPoint x)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul' le_rfl
    rcases le_total (w n x) (e x) with h|h
    · exact ((mul_le_mul' h le_rfl).trans_eq (by rw [sq])).trans le_add_self
    · exact ((mul_le_mul' le_rfl h).trans_eq (by rw [sq])).trans le_self_add
  refine (lintegral_mono hProd).trans ?_
  have hMeas : Measurable (fun x : Ω n ↦ (w n x)^2+(e x)^2) :=
    ((hw n).pow_const 2).add (he.pow_const 2)
  rw [lintegral_const_mul _ hMeas,lintegral_add_left ((hw n).pow_const 2)]
  have hE₂ : (∫⁻ x,(e x)^2 ∂ν n)≤E := by
    have h x : (e x)^2=ENNReal.ofReal (Real.exp ((2*a₀)*energy n x)) := by
      unfold e
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat,mul_assoc]
    simpa only [h] using hEn
  exact mul_le_mul' le_rfl (add_le_add hwn hE₂)

set_option maxHeartbeats 6800000 in
theorem exists_eventually_lintegral_crossoverBulkAngularAbsoluteExponent_pow_le
    (hk : 0<k) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0) (j : ℕ) (hj : 0<j)
    (l : ℕ→ℕ) (hL : ∀ᶠ n in atTop,3≤l n+1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hRank : ∀ᶠ n in atTop,(k:ℝ)≤W n)
    {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤K)
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    (Z : ∀ n,Ω n→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (w : ∀ n,Ω n→ℝ≥0∞) (hw : ∀ n,Measurable (w n))
    {B : ℝ≥0∞} (hB : B≠⊤) (hW₂ : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤B) :
    let ξ n (x : Ω n) (i : J[l n]) := ginibreCyclicCoordinateMatrix (Z n x) i
    let γ n (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
    let energy n (x : Ω n) := ∑ i,ginibreMatrixOperatorNorm (ξ n x i)^2
    (∀ A≥(0:ℝ),∃ E : ℝ≥0∞,E≠⊤ ∧
      ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp (A*energy n x)) ∂ν n)≤E) →
    ∃ ε>0,∃ C : ℝ≥0∞,C≠⊤ ∧
      ∀ (D : ∀ n,Set (Ω n)), (∀ n,MeasurableSet (D n)) →
      (∀ n x,x∈D n → ginibreOrderedFinProduct (γ n x)=1 ∧
        ∀ i,ginibreMatrixOperatorNorm (ξ n x i)≤ε) →
      ∀ᶠ n in atTop,∀ u₀ : U,
      let A (x : Ω n) := (D n).indicator (fun y ↦ Real.exp ‖crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n y) 0 i.val)‖) x
      (∫⁻ x,ENNReal.ofReal (‖A x‖^j) ∂(ν n).withDensity (w n))≤C :=
  exists_eventually_lintegral_crossoverBulkAngularAbsoluteExponent_pow_le_movingOffsets hk (fun _ ↦ d) (fun _ ↦ hd)
    (norm_nonneg _) (.of_forall fun _ ↦ le_rfl) j hj l hL W hW hRank hK hScale a ha ν Z hZ w hw hB hW₂

set_option maxHeartbeats 6800000 in
theorem exists_eventually_lintegral_crossoverBulkAngularSource_pow_le
    (hk : 0<k) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0) (j : ℕ) (hj : 0<j)
    (l : ℕ→ℕ) (hL : ∀ᶠ n in atTop,3≤l n+1)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) (hRank : ∀ᶠ n in atTop,(k:ℝ)≤W n)
    {K : ℝ} (hK : 0≤K)
    (hScale : ∀ᶠ n in atTop,W n*(Real.sqrt (W n*(l n+1:ℝ)))⁻¹≤K)
    (a : ℕ→ℂ) (ha : ∀ᶠ n in atTop,‖a n‖≤1)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    (Z : ∀ n,Ω n→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (w : ∀ n,Ω n→ℝ≥0∞) (hw : ∀ n,Measurable (w n))
    {B : ℝ≥0∞} (hB : B≠⊤) (hW₂ : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂ν n)≤B) :
    let ξ n (x : Ω n) (i : J[l n]) := ginibreCyclicCoordinateMatrix (Z n x) i
    let γ n (x : Ω n) := crossoverCompactDecodedChartIncrements (Z n x)
    let energy n (x : Ω n) := ∑ i,ginibreMatrixOperatorNorm (ξ n x i)^2
    (∀ A≥(0:ℝ),∃ E : ℝ≥0∞,E≠⊤ ∧
      ∀ᶠ n in atTop,(∫⁻ x,ENNReal.ofReal (Real.exp (A*energy n x)) ∂ν n)≤E) →
    ∃ ε>0,∃ C : ℝ≥0∞,C≠⊤ ∧
      ∀ (D : ∀ n,Set (Ω n)), (∀ n,MeasurableSet (D n)) →
      (∀ n x,x∈D n → ginibreOrderedFinProduct (γ n x)=1 ∧
        ∀ i,ginibreMatrixOperatorNorm (ξ n x i)≤ε) →
      ∀ᶠ n in atTop,∀ u₀ : U,
      let A (x : Ω n) := (D n).indicator (fun y ↦ Complex.exp
        (crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n y) 0 i.val))) x
      (∫⁻ x,ENNReal.ofReal (‖A x‖^j) ∂(ν n).withDensity (w n))≤C := by
  intro ξ γ energy hMom
  obtain ⟨ε,hε,C,hC,H⟩ :=
    exists_eventually_lintegral_crossoverBulkAngularAbsoluteExponent_pow_le hk d hd j hj l hL W hW hRank
      hK hScale a ha ν Z hZ w hw hB hW₂ hMom
  refine ⟨ε,hε,C,hC,?_⟩
  intro D hD hChart
  filter_upwards [H D hD hChart] with n hn
  intro u₀ A
  let E (x : Ω n) := crossoverSchurShiftedRadialExponent (a n) d (W n)
      (fun i : J[l n] ↦ u₀*ginibreGroupIntervalProduct (γ n x) 0 i.val)
  let Q (x : Ω n) := (D n).indicator (fun y ↦ Real.exp ‖E y‖) x
  refine (lintegral_mono (g:=fun x ↦ ENNReal.ofReal (‖Q x‖^j)) ?_).trans (hn u₀)
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases hx : x∈D n
  · change ‖(D n).indicator (fun y ↦ Complex.exp (E y)) x‖≤‖(D n).indicator (fun y ↦ Real.exp ‖E y‖) x‖
    rw [indicator_of_mem hx,indicator_of_mem hx,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Complex.norm_exp_le_exp_norm _
  · change ‖(D n).indicator (fun y ↦ Complex.exp (E y)) x‖≤‖(D n).indicator (fun y ↦ Real.exp ‖E y‖) x‖
    rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,norm_zero]

end NHBandPoisson
