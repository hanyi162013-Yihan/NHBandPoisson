module

public import NHBandPoisson.CrossoverCenterOrdinaryAngularPath
public import NHBandPoisson.CrossoverArcVaryingWeakTests

/-! Tightness of the compact path and the shrinking radial and
angular tubes identify the actual ordinary angular multiplier. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))

set_option maxHeartbeats 4200000 in
theorem eventually_crossoverCenterAngularGridExp_sub_on_compact
    {k : ℕ} (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 1))
    (a : U[k]) (d : ℕ → F[k] → ℂ) (d₀ : F[k] → ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (K : Set P[k]) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖Complex.exp ((σ n:ℂ) * crossoverSourceGridAverage (l n)
        (crossoverCenterAngularOrbitalTrace a (d n) p)) -
        Complex.exp (crossoverCenterAngularContinuumAction a d₀ p)‖ < ε := by
  let R (z : (F[k] → ℂ) × P[k]) := crossoverCenterAngularOrbitalTrace a z.1 z.2
  let g (p : P[k]) := Complex.exp (crossoverCenterAngularContinuumAction a d₀ p)
  let f (n : ℕ) (p : P[k]) := Complex.exp ((σ n:ℂ) * crossoverSourceGridAverage (l n) (R (d n,p)))
  have hR : Continuous R := continuous_crossoverCenterAngularOrbitalTrace a
  let A : (F[k] → ℂ) × P[k] → ℂ := fun z ↦ crossoverCenterAngularContinuumAction a z.1 z.2
  let ins : P[k] → (F[k] → ℂ) × P[k] := fun p ↦ (d₀,p)
  have hA : Continuous A := continuous_crossoverCenterAngularContinuumAction a
  have hIns : Continuous ins := continuous_const.prodMk continuous_id
  have hg : Continuous g := by
    change Continuous (Complex.exp ∘ A ∘ ins)
    exact Complex.continuous_exp.comp (hA.comp hIns)
  refine eventually_crossoverArc_uniformOn_compact_of_moving_paths hg (F:=f) ?_ hK hε
  intro m p p₀ hm hp
  have hRead : Tendsto (fun n ↦ R (d (m n),p n)) atTop (𝓝 (R (d₀,p₀))) :=
    (hR.continuousAt.tendsto).comp ((hd.comp hm).prodMk_nhds hp)
  let S := insert (R (d₀,p₀)) (range (fun n ↦ R (d (m n),p n)))
  have hS : IsCompact S := hRead.isCompact_insert_range
  have hError : Tendsto (fun n ↦ crossoverSourceGridAverage (l (m n)) (R (d (m n),p n)) -
      crossoverSourcePathIntegral (R (d (m n),p n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have hAvg := (hL.comp hm).eventually
      (eventually_norm_crossoverSourceGridAverage_sub_le_on_compact S hS (half_pos he))
    filter_upwards [hAvg] with n hn
    rw [dist_zero_right]
    exact (hn _ (mem_insert_of_mem _ (mem_range_self n))).trans_lt (half_lt_self he)
  have hIntegral := continuous_crossoverSourcePathIntegral.continuousAt.tendsto.comp hRead
  have hAverage := hError.add hIntegral
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hAverage
  have hσ' := Complex.continuous_ofReal.continuousAt.tendsto.comp (hσ.comp hm)
  have h := Complex.continuous_exp.continuousAt.tendsto.comp (hσ'.mul hAverage)
  simpa only [f,g,crossoverCenterAngularContinuumAction,R,Complex.ofReal_one,one_mul,
    Function.comp_def] using h

set_option maxHeartbeats 5400000 in
theorem tendsto_measure_crossoverCenterOrdinaryAngularFactor_sub
    {Ω : ℕ → Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    (k : ℕ) (l q : ℕ → ℕ) (N : ℕ → ℝ)
    (hL : Tendsto l atTop atTop) (hN : Tendsto N atTop atTop)
    (hScale : Tendsto (fun n ↦ (q n:ℝ) * ((l n+1:ℕ):ℝ) / N n) atTop (𝓝 1))
    (a : U[k]) (d : ℕ → F[k] → ℂ) (d₀ : F[k] → ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (γ : ∀ n,Ω n → Fin (l n+1) → U[k]) (R : ∀ n,Ω n → Fin (l n+1) → M[k])
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) :
    let P n (ω : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n ω)
    (∀ e > (0:ℝ≥0∞), ∃ K : Set P[k], IsCompact K ∧ ∀ᶠ n in atTop,μ n {x | P n x ∉ K} ≤ e) →
    Tendsto (fun n ↦ μ n {ω | ginibreOrderedFinProduct (γ n ω) ≠ 1 ∨
      ∃ i, s n < ‖(γ n ω i).val - 1‖ ∨ s n < ‖R n ω i - 1‖}) atTop (𝓝 0) →
    ∀ ε > 0, Tendsto (fun n ↦ μ n {ω |
      ε < ‖crossoverCenterOrdinaryAngularFactor (d n) (N n) (q n) (R n ω)
        (ginibreClosedHeightReadout a (γ n ω)) -
        Complex.exp (crossoverCenterAngularContinuumAction a d₀ (P n ω))‖}) atTop (𝓝 0) := by
  intro P hTight hBad ε hε
  let S := insert d₀ (range d)
  have hS : IsCompact S := hd.isCompact_insert_range
  let f (d : F[k] → ℂ) := ‖Matrix.diagonal d‖
  have hf : Continuous f := by
    have h : Continuous (Matrix.diagonal : (F[k] → ℂ) → M[k]) := continuous_id.matrix_diagonal
    exact h.norm
  obtain ⟨C,hC⟩ := (hS.image hf).bddAbove
  obtain ⟨δ,hδ,N₀,hN₀,hBound⟩ := exists_norm_crossoverCenterOrdinaryAngularFactor_sub_exp_le
    (k:=k+1) (D₀:=C) (half_pos hε)
  apply ENNReal.tendsto_nhds_zero.2
  intro η hη
  have hη₂ : (0:ℝ≥0∞) < η/2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨K,hK,hKT⟩ := hTight (η/2) hη₂
  have hGrid := eventually_crossoverCenterAngularGridExp_sub_on_compact l hL _ hScale a d d₀ hd K hK (half_pos hε)
  have hChart := ENNReal.tendsto_nhds_zero.1 hBad (η/2) hη₂
  filter_upwards [hKT,hGrid,hChart,hs.eventually_le_const hδ,hN.eventually_ge_atTop N₀,
    hL.eventually_ge_atTop 2,hScale.eventually_le_const (by norm_num : (1:ℝ)<2)]
    with n hKn hGridn hChn hSn hNn hLn hScn
  let S₁ : Set (Ω n) := {ω | ginibreOrderedFinProduct (γ n ω) ≠ 1 ∨
    ∃ i, s n < ‖(γ n ω i).val - 1‖ ∨ s n < ‖R n ω i - 1‖}
  let S₂ : Set (Ω n) := {ω | P n ω ∉ K}
  have hSub : {ω | ε < ‖crossoverCenterOrdinaryAngularFactor (d n) (N n) (q n) (R n ω)
      (ginibreClosedHeightReadout a (γ n ω)) -
      Complex.exp (crossoverCenterAngularContinuumAction a d₀ (P n ω))‖} ⊆ S₁∪S₂ := by
    intro ω hω
    by_contra h
    have hClosed : ginibreOrderedFinProduct (γ n ω) = 1 := by
      by_contra hn
      exact h (Or.inl (Or.inl hn))
    have hRad (i : Fin (l n+1)) : ginibreRadialEntryNorm (R n ω i - 1) ≤ δ :=
      (ginibreRadialEntryNorm_le_l2 _).trans ((le_of_not_gt fun hi ↦ h (Or.inl (Or.inr ⟨i,Or.inr hi⟩))).trans hSn)
    have hStep (i : Fin (l n+1)) :
        ginibreRadialEntryNorm ((ginibreClosedHeightReadout a (γ n ω) (finRotate (l n+1) i)).val -
          (ginibreClosedHeightReadout a (γ n ω) i).val) ≤ δ :=
      (norm_ginibreClosedHeightReadout_rotate_sub_entrywise_le a (γ n ω) hClosed i).trans
        ((le_of_not_gt fun hi ↦ h (Or.inl (Or.inr ⟨i,Or.inl hi⟩))).trans hSn)
    have hD : ginibreRadialEntryNorm (Matrix.diagonal (d n)) ≤ C :=
      (ginibreRadialEntryNorm_le_l2 _).trans (hC (mem_image_of_mem f (mem_insert_of_mem _ (mem_range_self n))))
    have h1 := hBound (by omega : 3 ≤ l n+1) hNn hScn (d n) (R n ω)
      (ginibreClosedHeightReadout a (γ n ω)) hD hRad hStep
    rw [crossoverCenterAngularOrbitalAverage_eq_gridAverage] at h1
    have hKω : P n ω ∈ K := by
      by_contra h'
      exact h (Or.inr h')
    let B := Complex.exp ((((q n:ℝ)*((l n+1:ℕ):ℝ)/N n:ℝ):ℂ) *
      crossoverSourceGridAverage (l n) (crossoverCenterAngularOrbitalTrace a (d n) (P n ω)))
    have h2 := hGridn (P n ω) hKω
    change ε < ‖crossoverCenterOrdinaryAngularFactor (d n) (N n) (q n) (R n ω)
      (ginibreClosedHeightReadout a (γ n ω)) -
      Complex.exp (crossoverCenterAngularContinuumAction a d₀ (P n ω))‖ at hω
    refine (not_lt_of_ge ?_) hω
    exact (norm_sub_le_norm_sub_add_norm_sub _ B _).trans
      ((add_le_add h1 h2.le).trans_eq (add_halves ε))
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans
    ((add_le_add hChn hKn).trans_eq ?_))
  rw [← two_mul,mul_comm,ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

end NHBandPoisson
