module

public import NHBandPoisson.GinibreMatrixExponentialTaylor

/-! Norm bounds for the second-order Baker–Campbell–Hausdorff approximation. -/

@[expose] public noncomputable section

open NormedSpace

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem norm_ginibreExp_sub_quadratic_le (X : A) (hX : ‖X‖ ≤ 1) :
    ‖exp X-(1+X+(1/2:ℝ) • X^2)‖ ≤ (Real.exp 1+1)*‖X‖^3 := by
  let Q := (1:A)+X+(1/2:ℝ) • X^2
  let T := (1/6:ℝ) • X^3
  have h : exp X-Q = (exp X-(Q+T))+T := by abel
  change ‖exp X-Q‖ ≤ _
  rw [h]
  have hT : ‖T‖ ≤ ‖X‖^3 := by
    unfold T
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/6)]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le X 3) (by norm_num)).trans
      (mul_le_of_le_one_left (by positivity) (by norm_num))
  calc
    _ ≤ ‖exp X-(Q+T)‖+‖T‖ := norm_add_le _ _
    _ ≤ Real.exp 1*‖X‖^4+‖X‖^3 := add_le_add (norm_ginibreExp_sub_cubic_le X hX) hT
    _ ≤ (Real.exp 1+1)*‖X‖^3 := by
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos (1:ℝ)).le (pow_nonneg (norm_nonneg X) 3))
        (sub_nonneg.mpr hX)]

theorem norm_ginibreExp_sub_one_sub_le (X : A) {r : ℝ} (hX : ‖X‖ ≤ r) (hr : r ≤ 1) :
    ‖exp X-1-X‖ ≤ (Real.exp 1+2)*r^2 := by
  let Q := (1/2:ℝ) • X^2
  have h : exp X-1-X = (exp X-(1+X+Q))+Q := by abel
  have hr₀ : 0 ≤ r := (norm_nonneg X).trans hX
  have hQ : ‖Q‖ ≤ r^2 := by
    unfold Q
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le X 2) (by norm_num)).trans
      ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans (by gcongr))
  rw [h]
  calc
    _ ≤ ‖exp X-(1+X+Q)‖+‖Q‖ := norm_add_le _ _
    _ ≤ (Real.exp 1+1)*‖X‖^3+r^2 := add_le_add
      (norm_ginibreExp_sub_quadratic_le X (hX.trans hr)) hQ
    _ ≤ (Real.exp 1+1)*r^3+r^2 := by gcongr
    _ ≤ (Real.exp 1+2)*r^2 := by
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ Real.exp 1+1 by positivity) (sq_nonneg r))
        (sub_nonneg.mpr hr)]

def ginibreBCHQuadratic (X Y : A) : A := X+Y+(1/2:ℝ) • (X*Y-Y*X)

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_ginibreBCHCommutator_le (X Y : A) {r : ℝ} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
    ‖(1/2:ℝ) • (X*Y-Y*X)‖ ≤ r^2 := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have h : ‖X*Y-Y*X‖ ≤ r*r+r*r :=
    (norm_sub_le _ _).trans (add_le_add ((norm_mul_le X Y).trans (by gcongr))
      ((norm_mul_le Y X).trans (by gcongr)))
  nlinarith

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_ginibreBCHQuadratic_le (X Y : A) {r : ℝ} (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r)
    (hr : r ≤ 1) : ‖ginibreBCHQuadratic X Y‖ ≤ 3*r := by
  have hr₀ : 0 ≤ r := (norm_nonneg X).trans hX
  unfold ginibreBCHQuadratic
  calc
    _ ≤ ‖X+Y‖+‖(1/2:ℝ) • (X*Y-Y*X)‖ := norm_add_le _ _
    _ ≤ (r+r)+r^2 := add_le_add ((norm_add_le X Y).trans (add_le_add hX hY))
      (norm_ginibreBCHCommutator_le X Y hX hY)
    _ ≤ 3*r := by nlinarith

private def ginibreExpProductQuadratic (X Y : A) : A :=
  1+X+Y+(1/2:ℝ) • X^2+(1/2:ℝ) • Y^2+X*Y

private theorem norm_ginibreExpProduct_sub_quadratic_le (X Y : A) {r : ℝ}
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (hr : r ≤ 1) :
    let B := Real.exp 1+2
    let C := Real.exp 1+1
    ‖exp X*exp Y-ginibreExpProductQuadratic X Y‖ ≤ (2*C+B*(1+B)+B)*r^3 := by
  let U := exp X-1
  let V := exp Y-1
  let B := Real.exp 1+2
  let C := Real.exp 1+1
  change ‖exp X*exp Y-ginibreExpProductQuadratic X Y‖ ≤ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr₀ : 0 ≤ r := (norm_nonneg X).trans hX
  have hU : ‖U-X‖ ≤ B*r^2 := norm_ginibreExp_sub_one_sub_le X hX hr
  have hV : ‖V-Y‖ ≤ B*r^2 := norm_ginibreExp_sub_one_sub_le Y hY hr
  have hV' : ‖V‖ ≤ (1+B)*r := by
    calc
      _ ≤ ‖V-Y‖+‖Y‖ := norm_le_norm_sub_add _ _
      _ ≤ B*r^2+r := add_le_add hV hY
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hB hr₀) (sub_nonneg.mpr hr)]
  let RX := exp X-(1+X+(1/2:ℝ) • X^2)
  let RY := exp Y-(1+Y+(1/2:ℝ) • Y^2)
  have hRX : ‖RX‖ ≤ C*r^3 := (norm_ginibreExp_sub_quadratic_le X (hX.trans hr)).trans (by gcongr)
  have hRY : ‖RY‖ ≤ C*r^3 := (norm_ginibreExp_sub_quadratic_le Y (hY.trans hr)).trans (by gcongr)
  have hForm : exp X*exp Y-ginibreExpProductQuadratic X Y =
      (RX+RY)+((U-X)*V+X*(V-Y)) := by
    unfold ginibreExpProductQuadratic RX RY U V
    noncomm_ring
  have hUV : ‖(U-X)*V‖ ≤ (B*(1+B))*r^3 :=
    (norm_mul_le _ _).trans ((mul_le_mul hU hV' (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl))
  have hXY : ‖X*(V-Y)‖ ≤ B*r^3 :=
    (norm_mul_le _ _).trans ((mul_le_mul hX hV (norm_nonneg _) hr₀).trans (by ring_nf; rfl))
  rw [hForm]
  calc
    _ ≤ (‖RX‖+‖RY‖)+(‖(U-X)*V‖+‖X*(V-Y)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (C*r^3+C*r^3)+((B*(1+B))*r^3+B*r^3) := add_le_add (add_le_add hRX hRY) (add_le_add hUV hXY)
    _ = _ := by change _ = (2*C+B*(1+B)+B)*r^3; ring

theorem exists_norm_ginibreExp_mul_sub_expBCH_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : A, ∀ r : ℝ, ‖X‖ ≤ r → ‖Y‖ ≤ r → r ≤ 1/3 →
      ‖exp X*exp Y-exp (ginibreBCHQuadratic X Y)‖ ≤ C*r^3 := by
  let C := Real.exp 1+1
  let B := Real.exp 1+2
  refine ⟨2*C+B*(1+B)+B+27*C+3,by dsimp [B,C]; positivity,fun X Y r hX hY hr ↦ ?_⟩
  let S := X+Y
  let T := (1/2:ℝ) • (X*Y-Y*X)
  let Z := ginibreBCHQuadratic X Y
  have hr₀ : 0 ≤ r := (norm_nonneg X).trans hX
  have hZ : ‖Z‖ ≤ 3*r := norm_ginibreBCHQuadratic_le X Y hX hY (by linarith)
  have hS : ‖S‖ ≤ 2*r := by
    calc
      _ ≤ ‖X‖+‖Y‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hT : ‖T‖ ≤ r^2 := norm_ginibreBCHCommutator_le X Y hX hY
  have hSquare : Z^2-S^2 = T*Z+S*T := by
    change (S+T)^2-S^2=T*(S+T)+S*T
    noncomm_ring
  have hQ : 1+Z+(1/2:ℝ) • Z^2-ginibreExpProductQuadratic X Y =
      (1/2:ℝ) • (Z^2-S^2) := by
    have hSq : S^2 = X^2+X*Y+Y*X+Y^2 := by dsimp [S]; noncomm_ring
    have hDouble : (1/2:ℝ) • (X*Y)+(1/2:ℝ) • (X*Y)=X*Y := by
      rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
    have hCross : (1/2:ℝ) • (X*Y-Y*X)-X*Y =
        -((1/2:ℝ) • (X*Y)+(1/2:ℝ) • (Y*X)) := by
      rw [smul_sub]
      calc
        _ = (((1/2:ℝ) • (X*Y)+(1/2:ℝ) • (X*Y))-X*Y)-
            ((1/2:ℝ) • (X*Y)+(1/2:ℝ) • (Y*X)) := by abel
        _ = _ := by rw [hDouble,sub_self,zero_sub]
    calc
      _ = (1/2:ℝ) • Z^2+((1/2:ℝ) • (X*Y-Y*X)-X*Y)-
          ((1/2:ℝ) • X^2+(1/2:ℝ) • Y^2) := by
        rw [ginibreExpProductQuadratic]
        change 1+(X+Y+(1/2:ℝ) • (X*Y-Y*X))+(1/2:ℝ) • Z^2-
          (1+X+Y+(1/2:ℝ) • X^2+(1/2:ℝ) • Y^2+X*Y) = _
        abel
      _ = _ := by rw [hCross,hSq,smul_sub,smul_add,smul_add,smul_add]; abel
  have hQ' : ‖1+Z+(1/2:ℝ) • Z^2-ginibreExpProductQuadratic X Y‖ ≤ 3*r^3 := by
    rw [hQ,hSquare,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have h : ‖T*Z+S*T‖ ≤ r^2*(3*r)+(2*r)*r^2 :=
      (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (by gcongr))
        ((norm_mul_le _ _).trans (by gcongr)))
    nlinarith [pow_nonneg hr₀ 3]
  have hR : ‖exp Z-(1+Z+(1/2:ℝ) • Z^2)‖ ≤ 27*C*r^3 := by
    refine (norm_ginibreExp_sub_quadratic_le Z (hZ.trans (by linarith))).trans ?_
    calc
      C*‖Z‖^3 ≤ C*(3*r)^3 := by gcongr
      _ = _ := by ring
  let Q := ginibreExpProductQuadratic X Y
  calc
    _ ≤ ‖exp X*exp Y-Q‖+‖Q-exp Z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖exp X*exp Y-Q‖+(‖Q-(1+Z+(1/2:ℝ) • Z^2)‖+‖(1+Z+(1/2:ℝ) • Z^2)-exp Z‖) :=
      add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ (2*C+B*(1+B)+B)*r^3+(3*r^3+27*C*r^3) := by
      refine add_le_add ?_ (add_le_add ?_ ?_)
      · exact norm_ginibreExpProduct_sub_quadratic_le X Y hX hY (by linarith)
      · rwa [norm_sub_rev]
      · rwa [norm_sub_rev]
    _ = _ := by ring

end NHBandPoisson
