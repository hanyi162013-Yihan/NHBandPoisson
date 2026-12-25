module

public import NHBandPoisson.GinibreSpectralBridgeScaledPhase
public import NHBandPoisson.GinibreCyclicHeatChartCover
public import NHBandPoisson.GinibreMatrixHeatEnergy
public import NHBandPoisson.GinibreIncrementLinearError
public import NHBandPoisson.GinibreAngularHeatCutoff

/-! Every sufficiently small unfiltered angular increment array lies
inside the retained chart where the smooth cutoff is exactly one. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6000000 in
theorem exists_ginibrePhysicalAngularCutoff_eq_one (k : ℕ) (hk : 0<k)
    {qMax R ε : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hR : 0<R) (hε : 0<ε) :
    ∃ θ>0, ∀ l : ℕ, ∀ q∈Icc 0 qMax,
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β (1-β)
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      ∀ y : Fin (l+1)→G[k], (∀ i,ginibreAngularStepEnergy (y i)<θ) →
        ∃ x∈S,E x=y ∧ ginibreAngularHeatCutoff ε (E (A x))=1 := by
  obtain ⟨B,hB,Hβ⟩ := exists_ginibreAngularIncrementWeight_abs_bound hq₀ hq₁
  obtain ⟨C,d,hC,hd,HLog⟩ := exists_norm_ginibreCyclicIncrementTransfer_sub_linear_le (k:=k) hk hq₀ hq₁
  obtain ⟨r,hr,_,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  let K := 2*(B+C)
  let m := min (Real.pi^2) (ε/2)
  let s := min (min R d) (min (min 1 (r/(2*B))) (Real.sqrt m/((k:ℝ)*K)))
  have hB' : 0<B := zero_lt_one.trans_le hB
  have hK : 0<K := by unfold K; positivity
  have hm : 0<m := lt_min (sq_pos_of_pos Real.pi_pos) (half_pos hε)
  have hs : 0<s := lt_min (lt_min hR hd)
    (lt_min (lt_min zero_lt_one (by positivity)) (by positivity))
  have hsR : s≤R := (min_le_left _ _).trans (min_le_left _ _)
  have hsD : s≤d := (min_le_left _ _).trans (min_le_right _ _)
  have hsOne : s≤1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBs : B*s<r := by
    have h := mul_le_mul_of_nonneg_left
      (show s≤r/(2*B) from (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hB'.le
    have he : B*(r/(2*B))=r/2 := by field_simp
    rw [he] at h
    exact h.trans_lt (half_lt_self hr)
  have hMs : (k:ℝ)*K*s≤Real.sqrt m := by
    rw [mul_comm ((k:ℝ)*K) s]
    exact (le_div_iff₀ (show 0<(k:ℝ)*K by positivity)).mp
      (show s≤Real.sqrt m/((k:ℝ)*K) from (min_le_right _ _).trans (min_le_right _ _))

  obtain ⟨_,θ,_,ζ,_,hθ,_,_,_,hζ,hExp,_,hCut,_,_⟩ :=
    exists_ginibreSpectralHeatBridge_linear_phase_le k hk hq₀ hq₁
      (show 0<(1:ℝ) from zero_lt_one) hs (show 0<(1:ℝ) from zero_lt_one)
  refine ⟨θ,hθ,?_⟩
  intro l q hq p β E A S y hy
  let ξ (i : Fin (l+1)) := ζ (y i)
  let x := ginibreCyclicCoordinateEncode ξ
  have hξ (i : Fin (l+1)) : (ξ i).IsHermitian := hζ (y i)
  have hx : x∈S := by
    intro i
    rw [ginibreCyclicCoordinateMatrix_encode ξ hξ i]
    exact (hCut _).trans hsR
  have hEx : E x=y :=
    ginibreProductExponential_encode_of_exp ξ hξ y (fun i ↦ (hExp (y i) (hy i)).2.symm)
  refine ⟨x,hx,hEx,ginibreAngularHeatCutoff_eq_one hε _ ?_⟩
  let Z := ginibreCyclicIncrementTransfer p β (1-β) ξ
  have hScale (a : ℝ) (ha : |a|≤B) (i : Fin (l+1)) : ‖a • ξ i‖≤B*s := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha (hCut _) (norm_nonneg _) hB'.le
  have hβ : |β|≤B := (Hβ q hq).1
  have hβ' : |1-β|≤B := (Hβ q hq).2
  have hZ (i : Fin (l+1)) : (Z i).IsHermitian :=
    hHerm _ _ ((hξ _).smul (IsSelfAdjoint.all _)) ((hξ i).smul (IsSelfAdjoint.all _))
      ((hScale β hβ _).trans_lt hBs) ((hScale (1-β) hβ' i).trans_lt hBs)
  have hZn (i : Fin (l+1)) : ‖Z i‖≤K*s := by
    let V := β • ξ (p i)+(1-β) • ξ i
    have hV : ‖V‖≤B*s+B*s := (norm_add_le _ _).trans
      (add_le_add (hScale β hβ _) (hScale (1-β) hβ' _))
    have hL : ‖Z i-V‖≤C*(‖ξ (p i)‖^2+‖ξ i‖^2) :=
      HLog q hq _ _ ((hCut _).trans hsD) ((hCut _).trans hsD)
    have hSquare (j : Fin (l+1)) : ‖ξ j‖^2≤s :=
      (pow_le_pow_left₀ (norm_nonneg _) (hCut _) 2).trans
        (by rw [pow_two]; exact mul_le_of_le_one_right hs.le hsOne)
    calc
      _ = ‖(Z i-V)+V‖ := by rw [sub_add_cancel]
      _ ≤ ‖Z i-V‖+‖V‖ := norm_add_le _ _
      _ ≤ C*(s+s)+(B*s+B*s) := add_le_add
        (hL.trans (mul_le_mul_of_nonneg_left (add_le_add (hSquare _) (hSquare _)) hC.le)) hV
      _ = _ := by unfold K; ring
  have hEZ : E (A x)=fun i ↦ ginibreHermitianExponential (Z i) (hZ i) := by
    change E (ginibreCyclicCoordinateTransfer p β (1-β) (ginibreCyclicCoordinateEncode ξ))=_
    rw [ginibreCyclicCoordinateTransfer_encode _ _ _ _ hξ]
    exact ginibreProductExponential_encode_of_exp Z hZ _ (fun _ ↦ rfl)
  intro i
  have hSq : ginibreHilbertSchmidtSq (Z i)≤m := calc
    _ ≤ (k:ℝ)^2*‖Z i‖^2 := ginibreHilbertSchmidtSq_le_operator _
    _ ≤ ((k:ℝ)*(K*s))^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZn i) 2) (sq_nonneg _)
    _ = ((k:ℝ)*K*s)^2 := by ring
    _ ≤ (Real.sqrt m)^2 := pow_le_pow_left₀ (by positivity) hMs 2
    _ = _ := Real.sq_sqrt hm.le
  rw [hEZ]
  exact ((ginibreAngularStepEnergy_hermitian_exponential_bounds (Z i) (hZ i) _ rfl
    (hSq.trans (min_le_left _ _))).2.trans hSq).trans (min_le_right _ _)

theorem exists_ginibreProductExponential_cyclicTransfer_stepEnergy_lt (k : ℕ)
    (hk : 0<k) {θ : ℝ} (hθ : 0<θ) :
    ∃ R>0,∀ {J : Type} [Fintype J],∀ {r : ℝ},r≤R →
      ∀ x∈ginibreCyclicTransferDomain (k:=k) (J:=J) r,
        ∀ i,ginibreAngularStepEnergy (ginibreProductExponential (k:=k) x i)<θ := by
  let m := min (Real.pi^2) (θ/2)
  let R := Real.sqrt m/(k:ℝ)
  have hm : 0<m := lt_min (sq_pos_of_pos Real.pi_pos) (half_pos hθ)
  have hK : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hR : 0<R := div_pos (Real.sqrt_pos.mpr hm) hK
  refine ⟨R,hR,?_⟩
  intro J _ r hr x hx i
  let A := ginibreCyclicCoordinateMatrix (k:=k) x i
  have hA : A.IsHermitian := by
    unfold A ginibreCyclicCoordinateMatrix
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hN : ‖A‖≤R := (hx i).trans hr
  have hSq : ginibreHilbertSchmidtSq A≤m := calc
    _ ≤ (k:ℝ)^2*‖A‖^2 := ginibreHilbertSchmidtSq_le_operator _
    _ ≤ ((k:ℝ)*R)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN 2) (sq_nonneg _)
    _ = m := by unfold R; rw [mul_comm (k:ℝ),div_mul_cancel₀ _ hK.ne',Real.sq_sqrt hm.le]
  exact ((ginibreAngularStepEnergy_hermitian_exponential_bounds A hA (ginibreProductExponential x i) rfl
    (hSq.trans (min_le_left _ _))).2.trans (hSq.trans (min_le_right _ _))).trans_lt (half_lt_self hθ)

end NHBandPoisson
