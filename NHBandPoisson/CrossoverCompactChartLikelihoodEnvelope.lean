module

public import NHBandPoisson.CrossoverCompactChartLikelihoodReadout
public import NHBandPoisson.GinibreClippedLogNorm

/-! A fixed energy cutoff gives the deterministic log-likelihood
envelope needed for uniform exponential moments at positive times. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 13000000 in
theorem exists_crossoverCompactChartLogAmplitude_envelope
    (hk : 0<k) {qMax m A ε : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hm₀ : 0≤m) (hm : m<1) (hA : 0<A) (hε : 0<ε)
    (ζ : G→M) (hHerm : ∀ u,(ζ u).IsHermitian)
    (hLog : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
      ginibreMatrixExponential (Complex.I • ζ u)=u.val) :
    ∃ t₀ ε₀ K : ℝ,0<t₀ ∧ 0<ε₀ ∧ ε₀≤ε ∧ 0<K ∧
      ∀ (l : ℕ) {t W q : ℝ},0<t → t≤t₀ → 0≤W → q∈Icc (0:ℝ) qMax →
        W*(1-q)/3=(2*t)⁻¹ → ∀ (X : Fin (l+1)×(Fin k×Fin k)→ℝ) (u : Fin (l+1)→G),
      let p := (finRotate (l+1)).symm
      let a := ginibreAngularIncrementWeight q
      (∀ i,ginibreAngularStepEnergy (u i)<ε₀) →
      ginibreCyclicCoordinateTransfer p a (1-a) X=ginibreCyclicCoordinateEncode (ζ ∘ u) →
      (∀ i,‖ginibreCyclicCoordinateMatrix X i‖≤
        A*ginibreGeometricMemory p m (fun j ↦ ‖ζ (u j)‖) i) →
      0<crossoverCompactCyclicHaarJacobian q X ∧ (∀ i,0<ginibreUnitaryHeatReal k t (u i)) ∧
      |crossoverCompactChartLogAmplitude t W q X (ζ ∘ u) u|≤
        K*((l+1:ℝ)*t+W*(∑ i,(ginibreAngularStepEnergy (u i))^2)+∑ i,ginibreAngularStepEnergy (u i)) := by
  obtain ⟨dA,hdA,hAction⟩ := exists_norm_ginibreCyclicOrdinaryAngularAction_error_le k hk hqMax₀ hqMax₁
  obtain ⟨B,hB,hAction⟩ := hAction m A hm₀ hm hA
  obtain ⟨C,dJ,hC,hdJ,hJac⟩ := exists_ginibreCyclicHaarJacobian_formula (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨dH,hdH,_,hProdHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  obtain ⟨t₀,s,ht₀,hs,hBound⟩ := exists_ginibreAngularHeatRealError_le k
  obtain ⟨K,hK,hBound⟩ := hBound m A B C hm₀ hm hA.le hB.le hC.le
  let r := min dA (min dJ (dH/(2*D)))
  have hr : 0<r := lt_min hdA (lt_min hdJ (div_pos hdH (by positivity)))
  let c := A/(1-m)
  have hc : 0<c := div_pos hA (sub_pos.mpr hm)
  let s₀ := min 1 (min (r/c) (Real.sqrt s/(2*((k:ℝ)+1))))
  have hs₀ : 0<s₀ := lt_min zero_lt_one (lt_min (div_pos hr hc) (div_pos (Real.sqrt_pos.2 hs) (by positivity)))
  obtain ⟨ε₀,_,η,hε₀,hε₀ε,_,_,_,_,hLogη,_,_,hNormη⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k) hε hs₀
  refine ⟨t₀,ε₀,K,ht₀,hε₀,hε₀ε,hK,?_⟩
  intro l t W q ht hSmall hW hq hScale X u p a hCut hCoords hMem
  let ξ := ginibreCyclicCoordinateMatrix X
  let z := ζ ∘ u
  let S := ginibreCyclicOrdinaryAngularAction p W q ξ
  let d := crossoverCompactCyclicLinearJacobian k l q
  let J := crossoverCompactCyclicHaarJacobian q X
  have hδz (i : Fin (l+1)) : ‖z i‖≤s₀ := by
    have hEq : ζ (u i)=η (u i) :=
      (hLog _ ((hCut i).trans_le hε₀ε)).1.trans (hLogη _ (hCut i)).1.symm
    change ‖ζ (u i)‖≤s₀
    rw [hEq]
    exact hNormη _
  have hZ (i : Fin (l+1)) : (z i).IsHermitian ∧ ginibreHilbertSchmidtSq (z i)<s ∧
      (u i).val=ginibreMatrixExponential (Complex.I • z i) := by
    refine ⟨hHerm _,?_,(hLog _ ((hCut i).trans_le hε₀ε)).2.symm⟩
    have hSmall' : ‖z i‖≤Real.sqrt s/(2*((k:ℝ)+1)) :=
      (hδz i).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h := (le_div_iff₀ (show 0<2*((k:ℝ)+1) by positivity)).mp hSmall'
    have h' : (k:ℝ)*‖z i‖≤Real.sqrt s/2 := by nlinarith only [h,norm_nonneg (z i)]
    have hSq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg (z i))) h' 2
    rw [mul_pow,div_pow,Real.sq_sqrt hs.le] at hSq
    exact (ginibreHilbertSchmidtSq_le_opNorm_sq _).trans_lt (hSq.trans_lt (by linarith))
  have hξ (i : Fin (l+1)) : (ξ i).IsHermitian := by
    dsimp only [ξ,ginibreCyclicCoordinateMatrix]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hR (i : Fin (l+1)) : ‖ξ i‖≤r := by
    calc
      _ ≤ A*(s₀/(1-m)) := (hMem i).trans (mul_le_mul_of_nonneg_left
        (ginibreGeometricMemory_le_const p hm₀ hm _ (fun _ ↦ norm_nonneg _) hδz i) hA.le)
      _ = c*s₀ := by dsimp only [c]; ring
      _ ≤ c*(r/c) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hc.le
      _ = r := by field_simp
  obtain ⟨ha,hb⟩ := hWeights q hq
  have hScaled {b : ℝ} (hb : |b|≤D) (i : Fin (l+1)) : ‖b • ξ i‖<dH := by
    rw [norm_smul,Real.norm_eq_abs]
    have hRD : r≤dH/(2*D) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ ≤ D*(dH/(2*D)) := mul_le_mul hb ((hR i).trans hRD) (norm_nonneg _) hD₀.le
      _ = dH/2 := by field_simp
      _ < dH := half_lt_self hdH
  have hH (i : Fin (l+1)) : (ginibreCyclicIncrementTransfer p a (1-a) ξ i).IsHermitian :=
    hProdHerm _ _ ((hξ (p i)).smul (IsSelfAdjoint.all a)) ((hξ i).smul (IsSelfAdjoint.all (1-a)))
      (hScaled ha _) (hScaled hb _)
  have hTrans : ginibreCyclicIncrementTransfer p a (1-a) ξ=z :=
    ginibreCyclicIncrementTransfer_eq_of_coordinate_eq p a (1-a) X z (fun i ↦ (hZ i).1) hH hCoords
  have hZ₁ (i : Fin (l+1)) : ‖z i‖≤1 := (hδz i).trans (min_le_left _ _)
  have hDiff (i : Fin (l+1)) : ‖ξ i-ξ i‖≤A*ginibreGeometricMemory p m (fun j ↦ ‖z j‖^2) i := by
    rw [sub_self,norm_zero]
    exact mul_nonneg hA.le (ginibreGeometricMemory_nonneg p hm₀ _ (fun _ ↦ sq_nonneg _) i)
  have hErr := hAction p q W hq hW ξ z ξ
    (fun i ↦ ⟨hξ i,(hR i).trans (min_le_left _ _)⟩) hZ₁ hMem hDiff hTrans
  have hReal : |S.re+(∑ i,ginibreHilbertSchmidtSq (z i))/(2*t)|≤B*(W*(∑ i,‖z i‖^4)+∑ i,‖z i‖^2) := by
    have h := (Complex.abs_re_le_norm _).trans hErr
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.I_mul_re,Complex.ofReal_im,
      neg_zero,add_zero,hScale,div_eq_mul_inv] at h ⊢
    simpa only [S,neg_mul,sub_neg_eq_add,mul_comm (2*t)⁻¹] using h
  have hd : 0<d := crossoverCompactCyclicLinearJacobian_pos hq.1 (hq.2.trans_lt hqMax₁)
  have hJ : ∃ e : ℝ,|e|≤C*∑ i,ginibreHilbertSchmidtSq (ξ i) ∧ J=d*Real.exp e :=
    hJac l q hq X (fun i ↦ (hR i).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h := hBound p t W d J ht hSmall hW hd ξ z u S hZ hMem hJ hReal
  exact ⟨h.1,h.2.1,by simpa only [crossoverCompactChartLogAmplitude_eq_heatRealError,
    Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h.2.2⟩

end NHBandPoisson
