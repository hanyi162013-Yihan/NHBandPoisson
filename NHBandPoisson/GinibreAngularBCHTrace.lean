module

public import NHBandPoisson.GinibreBCHLogarithm
public import NHBandPoisson.GinibreIncrementLogChart
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The commutator term has zero cross trace with the linear angular increment. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreAngularBCHCommutator (X Y : M) : M := (Complex.I/2) • (X*Y-Y*X)

theorem ginibreAngularBCHCommutator_eq_scaled (X Y : M) :
    ginibreAngularBCHCommutator X Y = (1/2:ℝ) • (Complex.I • (X*Y-Y*X)) := by
  have h : ((1/2:ℝ):ℂ)*Complex.I = Complex.I/2 := by push_cast; ring
  change (Complex.I/2) • (X*Y-Y*X) = ((1/2:ℝ):ℂ) • (Complex.I • (X*Y-Y*X))
  rw [smul_smul,h]

theorem ginibreHermitianBCHQuadratic_eq (X Y : M) :
    (-Complex.I) • ginibreBCHQuadratic (Complex.I • X) (Complex.I • Y) =
      X+Y+ginibreAngularBCHCommutator X Y := by
  have hProduct (A B : M) : (Complex.I • A)*(Complex.I • B) = -(A*B) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  have hScalar : (-Complex.I)*Complex.I = 1 := by rw [neg_mul,Complex.I_mul_I,neg_neg]
  rw [ginibreBCHQuadratic,smul_add,smul_add,smul_smul,smul_smul,hScalar,one_smul,one_smul,
    hProduct X Y,hProduct Y X,← neg_sub,ginibreAngularBCHCommutator_eq_scaled,
    smul_comm (-Complex.I) (1/2:ℝ),smul_neg,← neg_smul,neg_neg]
  congr 3
  abel

theorem trace_ginibreAngularBCHCommutator_cross (X Y : M) :
    ((X+Y)*ginibreAngularBCHCommutator X Y).trace = 0 := by
  rw [ginibreAngularBCHCommutator,Matrix.mul_smul,Matrix.trace_smul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_cycle' X Y X,Matrix.trace_mul_cycle' Y X Y]
  simp only [sub_self,add_zero,smul_zero]

theorem norm_ginibreAngularBCHCommutator_le (X Y : M) {r : ℝ} (hX : ‖X‖≤r) (hY : ‖Y‖≤r) :
    ‖ginibreAngularBCHCommutator X Y‖ ≤ r^2 := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  rw [ginibreAngularBCHCommutator_eq_scaled,norm_smul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),Complex.norm_I,one_mul]
  have h : ‖X*Y-Y*X‖ ≤ r*r+r*r :=
    (norm_sub_le _ _).trans (add_le_add ((norm_mul_le X Y).trans (by gcongr))
      ((norm_mul_le Y X).trans (by gcongr)))
  nlinarith

theorem exists_abs_ginibreHilbertSchmidtSq_logProduct_sub_add_le (hk : 0 < k) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ X Y : M, X.IsHermitian → Y.IsHermitian → ∀ r : ℝ,
        ‖X‖≤r → ‖Y‖≤r → r≤δ →
        |ginibreHilbertSchmidtSq (ginibreHermitianLogProduct X Y)-ginibreHilbertSchmidtSq (X+Y)| ≤
          C*r^4 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨A,d,hA,hd,hBch⟩ := exists_norm_ginibreHermitianLogProduct_sub_BCH_le (k:=k) hk
  obtain ⟨e,he,_,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  let δ := min 1 (min d (e/2))
  refine ⟨(k:ℝ)*(1+A^2+6*A),δ,by positivity,lt_min (by norm_num) (lt_min hd (by positivity)),
    fun X Y hXH hYH r hX hY hr ↦ ?_⟩
  have hr₀ : 0 ≤ r := (norm_nonneg X).trans hX
  have hr₁ : r ≤ 1 := hr.trans (min_le_left _ _)
  have hrd : r ≤ d := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hre : r < e := (hr.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by linarith)
  let S := X+Y
  let T := ginibreAngularBCHCommutator X Y
  let Z := ginibreHermitianLogProduct X Y
  let R := Z-(S+T)
  have hR : ‖R‖≤A*r^3 := by
    have h := hBch X Y r hX hY hrd
    rw [ginibreHermitianBCHQuadratic_eq] at h
    exact h
  have hT : ‖T‖≤r^2 := norm_ginibreAngularBCHCommutator_le X Y hX hY
  have hS : ‖S‖≤2*r := (norm_add_le X Y).trans (by linarith)
  have hST : ‖S+T‖≤3*r := (norm_add_le S T).trans ((add_le_add hS hT).trans (by nlinarith))
  have hZero : (S*T).trace=0 := trace_ginibreAngularBCHCommutator_cross X Y
  have hCross : (T*S).trace=0 := (Matrix.trace_mul_comm T S).trans hZero
  have hZ : Z=S+T+R := by dsimp [R]; abel
  have hTr : (Z^2).trace-(S^2).trace =
      (T^2+R^2+(S+T)*R+R*(S+T)).trace := by
    have hMat : Z^2-S^2 = T^2+R^2+(S+T)*R+R*(S+T)+(S*T+T*S) := by
      rw [hZ]
      noncomm_ring
    have hCrossTrace : (S*T+T*S).trace=0 := by rw [Matrix.trace_add,hZero,hCross,add_zero]
    rw [← Matrix.trace_sub,hMat,Matrix.trace_add,hCrossTrace,add_zero]
  have hTT : ‖T^2‖≤r^4 := (norm_pow_le T 2).trans (by
    calc
      ‖T‖^2 ≤ (r^2)^2 := by gcongr
      _ = r^4 := by ring)
  have hRR : ‖R^2‖≤A^2*r^4 := (norm_pow_le R 2).trans (by
    calc
      ‖R‖^2 ≤ (A*r^3)^2 := by gcongr
      _ = A^2*r^4*r^2 := by ring
      _ ≤ A^2*r^4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr₀ hr₁))
  have hL : ‖(S+T)*R‖≤3*A*r^4 := (norm_mul_le _ _).trans (by
    calc
      _ ≤ (3*r)*(A*r^3) := mul_le_mul hST hR (norm_nonneg _) (by positivity)
      _ = _ := by ring)
  have hU : ‖R*(S+T)‖≤3*A*r^4 := (norm_mul_le _ _).trans (by
    calc
      _ ≤ (A*r^3)*(3*r) := mul_le_mul hR hST (norm_nonneg _) (by positivity)
      _ = _ := by ring)
  have hSum : ‖T^2+R^2+(S+T)*R+R*(S+T)‖ ≤ (1+A^2+6*A)*r^4 := by
    calc
      _ ≤ ((‖T^2‖+‖R^2‖)+‖(S+T)*R‖)+‖R*(S+T)‖ :=
        (norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ ((r^4+A^2*r^4)+3*A*r^4)+3*A*r^4 := add_le_add (add_le_add (add_le_add hTT hRR) hL) hU
      _ = _ := by ring
  have hSH : S.IsHermitian := hXH.add hYH
  have hZH : Z.IsHermitian := hHerm X Y hXH hYH (hX.trans_lt hre) (hY.trans_lt hre)
  change |ginibreHilbertSchmidtSq Z-ginibreHilbertSchmidtSq S| ≤ _
  rw [ginibreHilbertSchmidtSq,ginibreHilbertSchmidtSq,hZH.eq,hSH.eq,← pow_two,← pow_two,
    ← Complex.sub_re,hTr]
  refine (Complex.abs_re_le_norm _).trans ((norm_trace_le_card_mul_ginibreMatrixOperatorNorm _).trans ?_)
  calc
    _ ≤ (k:ℝ)*((1+A^2+6*A)*r^4) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

end NHBandPoisson
