module

public import NHBandPoisson.GinibreHeatLocalLog
public import NHBandPoisson.GinibreAngularTracePhase
public import NHBandPoisson.GinibreLocalAngularAlgebra

/-! In Hermitian exponential coordinates the angular square is
exactly the squared Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "A" => AddCircle (2*Real.pi)

theorem ginibreHilbertSchmidtSq_hermitian_eigenvalues (X : M) (hX : X.IsHermitian) :
    ginibreHilbertSchmidtSq X = ∑ i : F, (hX.eigenvalues i)^2 := by
  let V := hX.eigenvectorUnitary
  let D := Matrix.diagonal (fun i : F ↦ (hX.eigenvalues i:ℂ))
  have hV : V.valᴴ*V.val=1 := Unitary.star_mul_self_of_mem V.property
  have h := hX.spectral_theorem
  have hX' : X=V.val*D*V.valᴴ := h
  unfold ginibreHilbertSchmidtSq
  rw [hX.eq]
  have hSq : (X*X).trace=(D*D).trace := by
    calc
      _ = (V.val*(D*D)*V.valᴴ).trace := by
        rw [hX']
        congr 1
        calc
          _ = V.val*D*(V.valᴴ*V.val)*D*V.valᴴ := by noncomm_ring
          _ = _ := by rw [hV,Matrix.mul_one,Matrix.mul_assoc V.val D D]
      _ = _ := by rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hV,Matrix.one_mul]
  rw [hSq]
  unfold D
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp only [Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re,pow_two]

theorem ginibreHermitian_exp_eq_unitary_angle_orbit (X : M) (hX : X.IsHermitian)
    (u : U) (hu : u.val=ginibreMatrixExponential (Complex.I • X)) :
    u=hX.eigenvectorUnitary*
      ginibreAngleDiagonalUnitary (fun i : F ↦ (hX.eigenvalues i:A))*hX.eigenvectorUnitary⁻¹ := by
  let V := hX.eigenvectorUnitary
  let D := Matrix.diagonal (fun i : F ↦ (hX.eigenvalues i:ℂ))
  let θ := hX.eigenvalues
  have hV : V.val*V.valᴴ=1 := Unitary.mul_star_self_of_mem V.property
  have hInv : V.val⁻¹=V.valᴴ := Matrix.inv_eq_right_inv hV
  have hUnit : IsUnit V.val := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hV)
  have hX' : X=V.val*D*V.valᴴ := hX.spectral_theorem
  have hScale : Complex.I • X=V.val*Matrix.diagonal (fun i : F ↦ Complex.I*(θ i:ℂ))*V.val⁻¹ := by
    rw [hX',hInv,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
    rfl
  have hCircle (i : F) : (AddCircle.toCircle (θ i:A):ℂ) = Complex.exp (Complex.I*(θ i:ℂ)) := by
    rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul,Circle.coe_exp,mul_comm]
  apply Subtype.ext
  change u.val=V.val*Matrix.diagonal (fun i : F ↦ (AddCircle.toCircle (θ i:A):ℂ))*V.valᴴ
  rw [hu,ginibreMatrixExponential,hScale,Matrix.exp_conj _ _ hUnit,Matrix.exp_diagonal,hInv]
  have he : (NormedSpace.exp (fun i : F ↦ Complex.I*(θ i:ℂ))) =
      (fun i ↦ NormedSpace.exp (Complex.I*(θ i:ℂ))) := Pi.exp_def _
  simp only [hCircle,he,Complex.exp_eq_exp_ℂ]

theorem exists_ginibreHeatMatrixLog_relative (rank : ℕ) :
    ∃ t₀ ε C : ℝ, 0<t₀ ∧ 0<ε ∧ 0<C ∧ ∀ (t : ℝ), 0<t → t≤t₀ →
      ∀ (X : Matrix (Fin rank) (Fin rank) ℂ), X.IsHermitian →
      ginibreHilbertSchmidtSq X<ε →
      ∀ u : ComplexUnitary (Fin rank), u.val=ginibreMatrixExponential (Complex.I • X) →
      let R := ginibreUnitaryHeatReal rank t u /
        (ginibreHeatGaussianPrefactor rank t*Real.exp (-ginibreHilbertSchmidtSq X/(2*t)))
      0<R ∧ |Real.log R|≤C*(t+ginibreHilbertSchmidtSq X) := by
  obtain ⟨T,C,hT,hC,hAngle⟩ := exists_ginibreHeatAngleReadout_log_relative rank
  let δ := ginibreHeatChartRadius rank
  have hδ : 0<δ := ginibreHeatChartRadius_pos rank
  refine ⟨T,δ^2,C,hT,sq_pos_of_pos hδ,hC,fun t ht htT X hX hSq u hu ↦ ?_⟩
  let θ := hX.eigenvalues
  have hHS : ginibreHilbertSchmidtSq X=∑ i : Fin rank, (θ i)^2 :=
    ginibreHilbertSchmidtSq_hermitian_eigenvalues X hX
  have hθ (i : Fin rank) : |θ i|<δ := by
    by_contra hi
    have hh : δ^2≤(θ i)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (le_of_not_gt hi) 2
    have hle := hh.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j)) (Finset.mem_univ i))
    exact (not_le_of_gt hSq) (hHS.symm ▸ hle)
  have hEq : ginibreUnitaryHeatReal rank t u = (ginibreHeatAngleReadout t θ).re := by
    unfold ginibreUnitaryHeatReal ginibreHeatAngleReadout
    rw [ginibreHermitian_exp_eq_unitary_angle_orbit X hX u hu,ginibreUnitarySpectralHeat_conj t ht]
  rw [hEq,hHS]
  exact hAngle t θ ht htT hθ

end NHBandPoisson
