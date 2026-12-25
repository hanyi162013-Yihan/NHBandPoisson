module

public import NHBandPoisson.GinibreUnitaryHeatScale
public import NHBandPoisson.GinibreUnitaryWrapPhase
public import NHBandPoisson.GinibreWeylGaussianIntegral

/-! The local unitary kernel is the Gaussian with the exact Haar
prefactor and sinc correction, up to an exponentially small error.
The estimate extends continuously across colliding eigenangles. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "κ" => ginibreWeylFrequencyCenter k

def ginibreHeatAngleReadout (t : ℝ) (θ : F → ℝ) : ℂ :=
  ginibreUnitarySpectralHeat k t (ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A)))

theorem continuous_ginibreHeatAngleReadout (t : ℝ) :
    Continuous (ginibreHeatAngleReadout (k:=k) t) :=
  (ginibreUnitarySpectralHeat k t).continuous.comp
    (continuous_ginibreAngleDiagonalUnitary.comp (continuous_pi fun i ↦
      (AddCircle.continuous_mk' _).comp (continuous_apply i)))

def ginibreHeatAnglePrefactor (k : ℕ) (t : ℝ) : ℝ :=
  ginibreHeatGaussianPrefactor k t * Real.exp (t*ginibreWeylZeroEnergy k/2)

theorem ginibreHeatAnglePrefactor_pos (k : ℕ) (t : ℝ) (ht : 0<t) :
    0<ginibreHeatAnglePrefactor k t :=
  mul_pos (ginibreHeatGaussianPrefactor_pos k t ht) (Real.exp_pos _)

private theorem ginibreAngle_toCircle_exp (x : ℝ) :
    (AddCircle.toCircle (x:A):ℂ) = Complex.exp (Complex.I*(x:ℂ)) := by
  rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul,Circle.coe_exp,mul_comm]

theorem ginibreHeatAngleReadout_vandermonde (t : ℝ) (θ : F → ℝ)
    (ht : 0<t) (ht1 : t≤1) (hθ : ∀ i, |θ i|≤1) :
    ((Matrix.vandermonde (fun i : F ↦ (θ i:ℂ))).det *
      (∏ i : F, ginibreGaussianPhase κ (θ i))) *
      ((ginibreUnitaryWrapSinc θ:ℂ) * ginibreHeatAngleReadout t θ) =
      (ginibreHeatAnglePrefactor k t:ℂ) *
        (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicColumn i.val t κ (θ j:ℂ)).det := by
  let N := ∏ j : F, (j.val.factorial:ℂ)
  let J := ∏ _ : FlagLowerEntry k, Complex.I
  let V := (Matrix.vandermonde (fun i : F ↦ (θ i:ℂ))).det
  let P := ∏ i : F, ginibreGaussianPhase κ (θ i)
  let Z := ginibreHeatAngleReadout t θ
  let S := (ginibreUnitaryWrapSinc θ:ℂ)
  let G := (ginibreHeatGaussianPrefactor k t:ℂ)
  let E := (Real.exp (t*ginibreWeylZeroEnergy k/2):ℂ)
  let B := (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicColumn i.val t κ (θ j:ℂ)).det
  have hN : N≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by exact_mod_cast i.val.factorial_ne_zero)
  have hJ : J≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Complex.I_ne_zero)
  have hRow : (∏ i : F, ginibreHeatHermiteRowFactor t i.val) = J*N*G := by
    rw [prod_ginibreHeatHermiteRowFactor]
    dsimp only [J,N,G]
    push_cast
    rfl
  have h := ginibreUnitarySpectralHeat_mul_vandermonde t ht (fun i : F ↦ (θ i:A))
  simp_rw [ginibreAngle_toCircle_exp] at h
  rw [det_ginibreUnitaryEigenangle_vandermonde_phase,
    ginibreWeylHeatMomentMatrix_eq_scaledHermiteColumns t θ ht ht1 hθ,
    Matrix.det_mul,Matrix.det_diagonal,hRow] at h
  change (N*(J*P*V*S))*Z=E*(J*N*G*B) at h
  change V*P*(S*Z) = (ginibreHeatAnglePrefactor k t:ℂ)*B
  rw [ginibreHeatAnglePrefactor,Complex.ofReal_mul]
  change V*P*(S*Z)=G*E*B
  apply mul_left_cancel₀ (mul_ne_zero hJ hN)
  calc
    _ = (N*(J*P*V*S))*Z := by ring
    _ = E*(J*N*G*B) := h
    _ = _ := by ring

private theorem norm_ginibreHeatAngleError_le_of_injective (t : ℝ) (θ : F → ℝ)
    (ht : 0<t) (ht1 : t≤1) (hθ : ∀ i, |θ i|≤ginibreHeatChartRadius k)
    (hinj : Function.Injective θ) (C : ℝ)
    (hC : ‖(Matrix.of fun i j : F ↦ ginibreHeatHolomorphicColumn i.val t κ (θ j:ℂ)).det -
      (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicHead i.val t κ (θ j:ℂ)).det‖ ≤
      C*Real.exp (-1/t)*‖(Matrix.vandermonde (fun i : F ↦ (θ i:ℂ))).det‖) :
    ‖(ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ -
      ((ginibreHeatAnglePrefactor k t * ginibreHeatDiagonalGaussian t θ:ℝ):ℂ)‖ ≤
      ginibreHeatAnglePrefactor k t*C*Real.exp (-1/t) := by
  let V := (Matrix.vandermonde (fun i : F ↦ (θ i:ℂ))).det
  let P := ∏ i : F, ginibreGaussianPhase κ (θ i)
  let Q := ginibreHeatAnglePrefactor k t
  let G := ginibreHeatDiagonalGaussian t θ
  let B := (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicColumn i.val t κ (θ j:ℂ)).det
  let B₀ := (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicHead i.val t κ (θ j:ℂ)).det
  have hQ : 0<Q := ginibreHeatAnglePrefactor_pos k t ht
  have hAngle : ∀ i, |θ i|≤1 := fun i ↦ (hθ i).trans
    ((ginibreHeatChartRadius_lt k).le.trans ((ginibreHeatCauchyRadius_le_half k).trans (by norm_num)))
  have hV : 0<‖V‖ := norm_pos_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
    (fun _ _ h ↦ hinj (Complex.ofReal_injective h)))
  have hP : ‖P‖=1 := by simp [P,norm_prod]
  have h₀ : B₀=V*P*(G:ℂ) := det_ginibreHeatHolomorphicHead t θ ht
  have h₁ : V*P*((ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ)=(Q:ℂ)*B :=
    ginibreHeatAngleReadout_vandermonde t θ ht ht1 hAngle
  have he : V*P*((ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ-(Q*G:ℝ)) =
      (Q:ℂ)*(B-B₀) := by
    rw [mul_sub,h₁,mul_sub,h₀,Complex.ofReal_mul]
    ring
  have hn := congrArg norm he
  simp only [norm_mul,hP,mul_one,Complex.norm_real,Real.norm_of_nonneg hQ.le] at hn
  apply (mul_le_mul_iff_of_pos_right hV).mp
  change ‖(ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ-(Q*G:ℝ)‖*‖V‖ ≤ _
  calc
    _ = Q*‖B-B₀‖ := (mul_comm _ _).trans hn
    _ ≤ Q*(C*Real.exp (-1/t)*‖V‖) := mul_le_mul_of_nonneg_left hC hQ.le
    _ = _ := by ring

theorem exists_norm_ginibreHeatAngleReadout_local (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (t : ℝ) (θ : Fin k → ℝ), 0<t → t≤1 →
      (∀ i, |θ i|<ginibreHeatChartRadius k) →
      ‖(ginibreUnitaryWrapSinc θ:ℂ)*ginibreHeatAngleReadout t θ -
        ((ginibreHeatAnglePrefactor k t * ginibreHeatDiagonalGaussian t θ:ℝ):ℂ)‖ ≤
        ginibreHeatAnglePrefactor k t*C*Real.exp (-1/t) := by
  obtain ⟨C,hC,hTail⟩ := exists_norm_ginibreDividedHeatTail_le k (ginibreWeylFrequencyCenter k)
  refine ⟨C,hC,fun t θ ht ht1 hθ ↦ ?_⟩
  let O : Set (Fin k → ℝ) := {a | ∀ i, |a i|<ginibreHeatChartRadius k}
  have hO : IsOpen O := by
    have h : O = ⋂ i : Fin k, {a : Fin k → ℝ | |a i|<ginibreHeatChartRadius k} := by
      ext a; simp [O]
    rw [h]
    exact isOpen_iInter_of_finite (fun i ↦ isOpen_lt (continuous_apply i).abs continuous_const)
  let L (a : Fin k → ℝ) : ℝ :=
    ‖(ginibreUnitaryWrapSinc a:ℂ)*ginibreHeatAngleReadout t a -
      ((ginibreHeatAnglePrefactor k t * ginibreHeatDiagonalGaussian t a:ℝ):ℂ)‖
  let q := ginibreHeatAnglePrefactor k t*C*Real.exp (-1/t)
  have hG : Continuous (ginibreHeatDiagonalGaussian (k:=k) t) := by
    unfold ginibreHeatDiagonalGaussian
    fun_prop
  have hL : Continuous L :=
    ((((Complex.continuous_ofReal.comp (continuous_ginibreUnitaryWrapSinc k)).mul
      (continuous_ginibreHeatAngleReadout t)).sub
        (Complex.continuous_ofReal.comp (continuous_const.mul hG))).norm)
  let B : Set (Fin k → ℝ) := {a | L a≤q}
  have hB : IsClosed B := isClosed_le hL continuous_const
  have hSub : O ∩ {a : Fin k → ℝ | Function.Injective a} ⊆ B := by
    rintro a ⟨ho,ha⟩
    have hc' (i : Fin k) : ‖(a i:ℂ)‖≤ginibreHeatChartRadius k := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using (ho i).le
    exact norm_ginibreHeatAngleError_le_of_injective t a ht ht1 (fun i ↦ (ho i).le) ha C
      (hTail t (fun i ↦ (a i:ℂ)) ht ht1 hc')
  exact closure_minimal hSub hB ((dense_ginibreRealInjectiveSpectra k).open_subset_closure_inter hO hθ)

end NHBandPoisson
