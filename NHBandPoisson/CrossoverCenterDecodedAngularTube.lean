module

public import NHBandPoisson.CrossoverCenterRetainedClosure
public import NHBandPoisson.CrossoverCenterPhysicalLeftDeterminantLimit
public import NHBandPoisson.GinibreRingRelativeUnitaryLinear

/-! A sufficiently small heat cutoff stays in any fixed decoded
physical angular tube. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 3300000 in
theorem CrossoverCenterAngularChart.exists_ae_decoded_angularTube
    {k : ℕ} {l : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k+1]→M[k+1]} {Z : ∀ n,(J[l n]→G[k+1])→V[k+1,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n)) {r : ℝ} (hr : 0<r) :
    ∃ b₀>0, b₀≤δ ∧ ∀ {b : ℝ}, b≤b₀ → ∀ n (t : ℝ),
      let ν := (ginibreSpectralHeatBridge (k+1) t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      ∀ᵐ u ∂ν,
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n u))=1 ∧
        (∀ i,‖ginibreCyclicCoordinateMatrix (Z n u) i‖≤r ∧
          ‖(crossoverCompactDecodedChartIncrements (Z n u) i).val-1‖≤r) := by
  let C := Real.exp 1+2
  let s := min 1 (r/C)
  have hC : 1≤C := by unfold C; linarith only [Real.exp_nonneg 1]
  have hC₀ : 0<C := zero_lt_one.trans_le hC
  have hs : 0<s := lt_min zero_lt_one (div_pos hr hC₀)
  let q := s/((k:ℝ)+2)
  have hq : 0<q := by unfold q; positivity
  obtain ⟨a,ζ₀,Z₀,ha,haδ,_,_,_,_,hAgree,hSize,_,_⟩ :=
    h.exists_small_extension hδ hζ hZ hq zero_lt_one
  obtain ⟨e,he,_,hClosed⟩ := h.exists_ae_decoded_closed hδ hζ hZ
  refine ⟨min a e,lt_min ha he,(min_le_left _ _).trans haδ,?_⟩
  intro b hb n t ν
  let A : Set (J[l n]→G[k+1]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<b}
  have hA : MeasurableSet A := by
    rw [show A=⋂ i : J[l n],{u : J[l n]→G[k+1] | ginibreAngularStepEnergy (u i)<b} by ext; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  have hNull : ν Aᶜ=0 := by
    unfold ν
    rw [withDensity_apply _ hA.compl]
    exact setLIntegral_eq_zero hA.compl fun u hu ↦ by
      unfold crossoverCenterAngularCompactLikelihood
      rw [indicator_of_notMem (show u∉A from hu),ENNReal.ofReal_zero]
      rfl
  filter_upwards [hClosed (hb.trans (min_le_right _ _)) n t,ae_iff.mpr hNull] with u hu (huA : u∈A)
  refine ⟨hu,fun i ↦ ?_⟩
  have hS : ‖ginibreCyclicCoordinateMatrix (Z n u) i‖≤s := by
    rw [← hAgree n u (fun j ↦ (huA j).trans_le (hb.trans (min_le_left _ _)))]
    refine (norm_ginibreL2Operator_le_card_mul_operator _).trans
      ((mul_le_mul_of_nonneg_left (hSize n u i) (Nat.cast_nonneg (k+1))).trans ?_)
    calc
      ((k+1:ℕ):ℝ)*q ≤ ((k:ℝ)+2)*q := mul_le_mul_of_nonneg_right (by push_cast; linarith) hq.le
      _ = s := by unfold q; field_simp
  have hsR : s≤r := (min_le_right _ _).trans (div_le_self hr.le hC)
  refine ⟨hS.trans hsR,?_⟩
  let Y : M[k+1] := ginibreCyclicCoordinateMatrix (Z n u) i
  change ‖ginibreMatrixExponential (Complex.I • Y)-1‖≤r
  have hY : ‖Complex.I • Y‖=‖Y‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  have hOne : ‖Complex.I • Y‖≤1 := hY.trans_le (hS.trans (min_le_left _ _))
  have hExp := norm_ginibreMatrixExponential_sub_one_le_l2 (k:=k) (Complex.I • Y) hOne
  refine hExp.trans ?_
  rw [hY]
  exact (mul_le_mul_of_nonneg_left (hS.trans (min_le_right _ _)) hC₀.le).trans_eq (by field_simp)

end NHBandPoisson
