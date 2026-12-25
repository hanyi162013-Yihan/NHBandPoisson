module

public import NHBandPoisson.CrossoverSpatialFullPinDifferenceMass
public import NHBandPoisson.CrossoverSpatialCriticalCutoffRemoval

/-! The full spatial source difference tends to zero in normalized
Gaussian comparison units at positive finite aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

set_option maxHeartbeats 12500000 in
theorem crossoverSpatialMicroscopicPinDifferenceMass_lintegral_le_exceptions (k l W : ℕ) (hW : 0 < W)
    (V : X[k,l] → N[k,l]) (hV : Measurable V) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r₀ r q : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let μ := ginibreFrameNormalizedTrueTangentMeasure k l W 0
    (∫⁻ x, crossoverSpatialMicroscopicPinDifferenceMassOn k l W x (V x) ξ a univ ∂μ) ≤
      crossoverSpatialExceptionMass k l W V z a ε r₀ r q +
      crossoverSpatialExceptionMass k l W V z 0 ε r₀ r q +
      ∫⁻ x in (crossoverSpatialPositiveDefectDomain r₀)ᶜ,
        crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x (V x) ξ a r q ∂μ := by
  intro ε z μ
  let S := crossoverSpatialPositiveDefectDomain (k:=k) (l:=l) r₀
  let A := crossoverSpatialRegularRadialAngularDomain k l r q
  let f (x : X[k,l]) := crossoverSpatialMicroscopicPinDifferenceMassOn k l W x (V x) ξ a univ
  let d (x : X[k,l]) := crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x (V x) ξ a r q
  let n (source : J[l] → ℂ) (x : X[k,l]) := crossoverSpatialPhysicalFullStrictMass k l W x (V x) z source ε
  let nBad (source : J[l] → ℂ) (x : X[k,l]) :=
    crossoverSpatialPhysicalDefectStrictMass k l W x (V x) z source ε r q 0
  have hn (source : J[l] → ℂ) : Measurable (n source) := by
    have hEq (x : X[k,l]) : n source x =
        crossoverSpatialMicroscopicPinMassOn k l W x (V x) ξ source univ :=
      (crossoverSpatialMicroscopicPinMassOn_univ k l W hW x (V x) ξ source).symm
    rw [funext hEq]
    exact measurable_crossoverSpatialMicroscopicPinMassOn k l W V hV ξ source univ
  have hnBad (source : J[l] → ℂ) : Measurable (nBad source) := by
    have hEq (x : X[k,l]) : nBad source x =
        crossoverSpatialMicroscopicPinMassOn k l W x (V x) ξ source Aᶜ :=
      (crossoverSpatialMicroscopicPinMassOn_defect k l W hW x (V x) ξ source r q).symm
    rw [funext hEq]
    exact measurable_crossoverSpatialMicroscopicPinMassOn k l W V hV ξ source Aᶜ
  have hPos : (∫⁻ x in S, f x ∂μ) ≤ (∫⁻ x in S, n a x ∂μ) + ∫⁻ x in S, n 0 x ∂μ := by
    rw [← lintegral_add_left (hn a)]
    apply lintegral_mono
    intro x
    have h := crossoverSpatialMicroscopicPinDifferenceMassOn_le_sum k l W x (V x) ξ a univ
    rw [crossoverSpatialMicroscopicPinMassOn_univ k l W hW x (V x) ξ a,
      crossoverSpatialMicroscopicPinMassOn_univ k l W hW x (V x) ξ 0] at h
    exact h
  have hRet : (∫⁻ x in Sᶜ, f x ∂μ) ≤
      ((∫⁻ x in Sᶜ, nBad a x ∂μ) + ∫⁻ x in Sᶜ, nBad 0 x ∂μ) + ∫⁻ x in Sᶜ, d x ∂μ := by
    have hAdd : Measurable (fun x ↦ nBad a x+nBad 0 x) := (hnBad a).add (hnBad 0)
    rw [← lintegral_add_left (hnBad a), ← lintegral_add_left hAdd]
    apply lintegral_mono
    intro x
    have h := crossoverSpatialMicroscopicPinDifferenceMassOn_le_sum k l W x (V x) ξ a Aᶜ
    rw [crossoverSpatialMicroscopicPinMassOn_defect k l W hW x (V x) ξ a r q,
      crossoverSpatialMicroscopicPinMassOn_defect k l W hW x (V x) ξ 0 r q] at h
    have hx := crossoverSpatialMicroscopicPinDifferenceMassOn_univ_eq k l W x (V x) ξ a A
      (measurableSet_crossoverSpatialRegularRadialAngularDomain k l r q)
    change f x = crossoverSpatialMicroscopicPinDifferenceMassOn k l W x (V x) ξ a A +
      crossoverSpatialMicroscopicPinDifferenceMassOn k l W x (V x) ξ a Aᶜ at hx
    change f x ≤ (nBad a x + nBad 0 x) + d x
    rw [hx, crossoverSpatialMicroscopicPinDifferenceMassOn_regular]
    have h' : crossoverSpatialMicroscopicPinDifferenceMassOn k l W x (V x) ξ a Aᶜ ≤
        nBad a x+nBad 0 x := h
    exact (add_le_add_right h' (d x)).trans_eq (add_comm (d x) (nBad a x+nBad 0 x))
  change (∫⁻ x, f x ∂μ) ≤ _
  rw [← lintegral_add_compl f (measurableSet_crossoverSpatialPositiveDefectDomain r₀)]
  refine (add_le_add hPos hRet).trans_eq ?_
  change _ = (((∫⁻ x in S, n a x ∂μ) + ∫⁻ x in Sᶜ, nBad a x ∂μ) +
      ((∫⁻ x in S, n 0 x ∂μ) + ∫⁻ x in Sᶜ, nBad 0 x ∂μ)) + ∫⁻ x in Sᶜ, d x ∂μ
  ac_rfl

set_option maxHeartbeats 9200000 in
theorem tendsto_crossoverSpatialMicroscopicPinDifferenceMass (k : ℕ)
    {γ K B₀ D₀ : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB₀ : 0 ≤ B₀) (hD₀ : 0 ≤ D₀)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ))
    (ξ : (n : ℕ) → F[k] → ℂ) (a : (n : ℕ) → J[l n] → ℂ)
    (hSource : ∀ᶠ n in atTop, ‖Matrix.diagonal (ξ n)‖ ≤ B₀ ∧ (∀ i, ‖a n i‖ ≤ K) ∧
      (∀ i, ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)-a n i • (1:M[k])) ≤ D₀) ∧
      ginibreHilbertSchmidtSq (Matrix.diagonal (ξ n)) ≤ D₀) :
    Tendsto (fun n ↦ ∫⁻ x, crossoverSpatialMicroscopicPinDifferenceMassOn k (l n) (W n) x
      (crossoverSpatialPhysicalComplement x) (ξ n) (a n) univ
      ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases hInf : b = ⊤
  · simp [hInf]
  let p := b.toReal/3
  have hp : 0 < p := div_pos (ENNReal.toReal_pos hb.ne' hInf) (by norm_num)
  let V (n : ℕ) (x : X[k,l n]) := crossoverSpatialPhysicalComplement x
  have hVm (n : ℕ) : Measurable (V n) := measurable_crossoverSpatialPhysicalComplement
  have hV : ∀ᶠ n in atTop, ∀ (x : X[k,l n]),
      let U := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (V n x)ᴴ*(V n x) = 1 ∧ (V n x)*(V n x)ᴴ+U*Uᴴ = 1 :=
    .of_forall fun _ x ↦ crossoverSpatialPhysicalComplement_grams x
  obtain ⟨r₀,r,q,_,hEx,hEx₀,hReg⟩ := exists_eventually_crossoverSpatialRegularPinDifferenceStrictMass_le
    k hγ hK hB₀ hD₀ l W hl hW hWpos hRatio ξ a hSource V hVm hV hp
  have hpE := ENNReal.ofReal_pos.mpr hp
  filter_upwards [hEx.eventually_le_const hpE,hEx₀.eventually_le_const hpE,hReg] with n hx hx₀ hr
  have h := crossoverSpatialMicroscopicPinDifferenceMass_lintegral_le_exceptions k (l n) (W n)
    (hWpos n) (V n) (hVm n) (ξ n) (a n) (r₀ n) (r n) (q n)
  refine h.trans ((add_le_add (add_le_add hx hx₀) hr).trans_eq ?_)
  rw [← ENNReal.ofReal_add hp.le hp.le, ← ENNReal.ofReal_add (by positivity : 0 ≤ p+p) hp.le,
    show p+p+p = b.toReal by unfold p; ring, ENNReal.ofReal_toReal hInf]

end NHBandPoisson
