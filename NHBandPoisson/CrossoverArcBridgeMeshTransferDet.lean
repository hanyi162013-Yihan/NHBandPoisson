module

public import NHBandPoisson.CrossoverArcBridgeMeshTraceL2

/-! The Euler determinant's two fields cancel at the same site,
leaving a deterministic product bounded independently of the paths. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcBridgeMeshTransferDet (r s : ℂ) (d : ℝ) (n : ℕ) : ℂ :=
  let δ : ℂ := ((1/(n+1):ℝ):ℂ)
  ∏ j ∈ Finset.range (n+1), (1-δ^2*r*s*crossoverArcIntervalMark d (crossoverArcMeshTime n j))

theorem det_crossoverArcBridgeMeshTransfer_eq (r s : ℂ) (d : ℝ) (n : ℕ) (m : ℤ) (f : P×P) :
    (crossoverArcBridgeMeshTransfer r s d n m f).det=crossoverArcBridgeMeshTransferDet r s d n := by
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  let δ : ℂ := ((1/(n+1):ℝ):ℂ)
  change (crossoverArcEulerTransfer r s δ (p ∘ crossoverArcMeshTime n)
    (q ∘ crossoverArcMeshTime n) (n+1)).det=_
  rw [det_crossoverArcEulerTransfer]
  apply Finset.prod_congr rfl
  intro j _
  let t := crossoverArcMeshTime n j
  have hEq : p t*q t=crossoverArcIntervalMark d t := by
    change (crossoverArcIntervalMark d t*Complex.exp (-crossoverArcBridgePhaseOnLine m f t))*
      Complex.exp (crossoverArcBridgePhaseOnLine m f t)=_
    rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  change 1-δ^2*r*s*p t*q t=1-δ^2*r*s*crossoverArcIntervalMark d t
  rw [mul_assoc (δ^2*r*s),hEq]

theorem norm_crossoverArcBridgeMeshTransferDet_le (r s : ℂ) (d : ℝ) (n : ℕ) :
    ‖crossoverArcBridgeMeshTransferDet r s d n‖≤Real.exp ‖r*s‖ := by
  let δ : ℂ := ((1/(n+1):ℝ):ℂ)
  let x := ‖δ‖^2*‖r*s‖
  change ‖∏ j ∈ Finset.range (n+1), (1-δ^2*r*s*crossoverArcIntervalMark d (crossoverArcMeshTime n j))‖≤_
  rw [norm_prod]
  have h (j : ℕ) :
      ‖1-δ^2*r*s*crossoverArcIntervalMark d (crossoverArcMeshTime n j)‖≤Real.exp x := by
    have hOne : 1+x≤Real.exp x := by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp x
    refine (norm_sub_le _ _).trans (le_trans ?_ hOne)
    rw [norm_one,show δ^2*r*s=δ^2*(r*s) by ring,norm_mul,norm_mul (δ^2),norm_pow]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      (norm_crossoverArcIntervalMark_le_one d _))
  have hProd := Finset.prod_le_prod₀ (s:=Finset.range (n+1)) (fun j _ ↦ norm_nonneg
    (1-δ^2*r*s*crossoverArcIntervalMark d (crossoverArcMeshTime n j))) (fun j _ ↦ h j)
  refine hProd.trans ?_
  rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
  have hScale : ((n+1:ℕ):ℝ)*x=(1/(n+1):ℝ)*‖r*s‖ := by
    dsimp only [x,δ]
    rw [Nat.cast_succ,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [hScale]
  have hn : (0:ℝ)<n+1 := by positivity
  have hδ : (1/(n+1):ℝ)≤1 := (div_le_one hn).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg _) hδ)

end NHBandPoisson
