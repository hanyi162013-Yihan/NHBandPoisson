module

public import NHBandPoisson.GinibreBCHExponential

/-! The cubic BCH polynomial has exponential error of order four in
the input norms. -/

@[expose] public noncomputable section

open NormedSpace

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def crossoverBCHCubic (X Y : A) : A :=
  let K := X*Y-Y*X
  ginibreBCHQuadratic X Y+(1/12:ℝ) • (X*K-K*X-(Y*K-K*Y))

private def expCubicPolynomial (X : A) : A := 1+X+(1/2:ℝ) • X^2+(1/6:ℝ) • X^3

private def expProductCubicPolynomial (X Y : A) : A :=
  expCubicPolynomial X+expCubicPolynomial Y-1+X*Y+X*((1/2:ℝ) • Y^2)+((1/2:ℝ) • X^2)*Y

omit [CompleteSpace A] in
private theorem norm_expCubicPolynomial_le (X : A) {r : ℝ} (hX : ‖X‖≤r) (hr : r≤1) :
    ‖expCubicPolynomial X‖≤4 := by
  have h₂ : ‖(1/2:ℝ) • X^2‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have h := (norm_pow_le X 2).trans (pow_le_one₀ (norm_nonneg _) (hX.trans hr))
    nlinarith only [h,norm_nonneg (X^2)]
  have h₃ : ‖(1/6:ℝ) • X^3‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/6)]
    have h := (norm_pow_le X 3).trans (pow_le_one₀ (norm_nonneg _) (hX.trans hr))
    nlinarith only [h,norm_nonneg (X^3)]
  unfold expCubicPolynomial
  calc
    _ ≤ ((‖(1:A)‖+‖X‖)+‖(1/2:ℝ) • X^2‖)+‖(1/6:ℝ) • X^3‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by rw [norm_one]; linarith only [hX,hr,h₂,h₃]

omit [NormOneClass A] [CompleteSpace A] in
private theorem norm_quadratic_cubic_terms_le (X : A) {r : ℝ} (hX : ‖X‖≤r) :
    ‖(1/2:ℝ) • X^2‖≤r^2 ∧ ‖(1/6:ℝ) • X^3‖≤r^3 := by
  have hr : 0≤r := (norm_nonneg X).trans hX
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have h := (norm_pow_le' X (by decide : 0<(2:ℕ))).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
    nlinarith only [h,sq_nonneg r]
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/6)]
    have h := (norm_pow_le' X (by decide : 0<(3:ℕ))).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
    nlinarith only [h,pow_nonneg hr 3]

private theorem norm_expProduct_sub_cubicPolynomial_le (X Y : A) {r : ℝ}
    (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hr : r≤1) :
    ‖exp X*exp Y-expProductCubicPolynomial X Y‖≤
      ((Real.exp 1+8)*Real.exp 1+6)*r^4 := by
  have h₀ : 0≤r := (norm_nonneg X).trans hX
  let PX := expCubicPolynomial X
  let PY := expCubicPolynomial Y
  let QX := (1/2:ℝ) • X^2
  let QY := (1/2:ℝ) • Y^2
  let CX := (1/6:ℝ) • X^3
  let CY := (1/6:ℝ) • Y^3
  obtain ⟨hQX,hCX⟩ := norm_quadratic_cubic_terms_le X hX
  obtain ⟨hQY,hCY⟩ := norm_quadratic_cubic_terms_le Y hY
  have hP (Z : A) (hZ : ‖Z‖≤r) : ‖exp Z-expCubicPolynomial Z‖≤Real.exp 1*r^4 :=
    (norm_ginibreExp_sub_cubic_le Z (hZ.trans hr)).trans (by gcongr)
  have hPY : ‖exp Y‖≤Real.exp 1+4 := by
    refine (norm_le_norm_sub_add (exp Y) PY).trans ?_
    have h := (pow_le_one₀ h₀ hr : r^4≤1)
    exact add_le_add ((hP Y hY).trans (mul_le_of_le_one_right (Real.exp_pos _).le h))
      (norm_expCubicPolynomial_le Y hY hr)
  have hA : ‖exp X*exp Y-PX*PY‖≤((Real.exp 1+8)*Real.exp 1)*r^4 := by
    have hEq : exp X*exp Y-PX*PY=(exp X-PX)*exp Y+PX*(exp Y-PY) := by noncomm_ring
    rw [hEq]
    calc
      _ ≤ ‖exp X-PX‖*‖exp Y‖+‖PX‖*‖exp Y-PY‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (Real.exp 1*r^4)*(Real.exp 1+4)+4*(Real.exp 1*r^4) := by
        exact add_le_add (mul_le_mul (hP X hX) hPY (norm_nonneg _) (by positivity))
          (mul_le_mul (norm_expCubicPolynomial_le X hX hr) (hP Y hY) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hBC : r^3≤r^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr
  have hMX : ‖QX+CX‖≤2*r^2 :=
    (norm_add_le _ _).trans ((add_le_add hQX (hCX.trans hBC)).trans_eq (by ring))
  have hMY : ‖QY+CY‖≤2*r^2 :=
    (norm_add_le _ _).trans ((add_le_add hQY (hCY.trans hBC)).trans_eq (by ring))
  have hB : ‖PX*PY-expProductCubicPolynomial X Y‖≤6*r^4 := by
    have hEq : PX*PY-expProductCubicPolynomial X Y=(QX+CX)*(QY+CY)+X*CY+CX*Y := by
      simp only [PX,PY,expProductCubicPolynomial,expCubicPolynomial,QX,QY,CX,CY,
        add_mul,mul_add,one_mul,mul_one,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
        smul_add,smul_smul]
      module
    rw [hEq]
    calc
      _ ≤ (‖QX+CX‖*‖QY+CY‖+‖X‖*‖CY‖)+‖CX‖*‖Y‖ := by
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
      _ ≤ ((2*r^2)*(2*r^2)+r*r^3)+r^3*r := by
        exact add_le_add (add_le_add (mul_le_mul hMX hMY (norm_nonneg _) (by positivity))
          (mul_le_mul hX hCY (norm_nonneg _) h₀)) (mul_le_mul hCX hY (norm_nonneg _) (by positivity))
      _ = _ := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (PX*PY) _).trans ((add_le_add hA hB).trans_eq (by ring))

omit [NormOneClass A] [CompleteSpace A] in
private theorem crossoverBCHCubic_exponential_polynomial (X Y : A) :
    let S := X+Y
    let T := (1/2:ℝ) • (X*Y-Y*X)
    1+crossoverBCHCubic X Y+(1/2:ℝ) • (S^2+S*T+T*S)+(1/6:ℝ) • S^3=
      expProductCubicPolynomial X Y := by
  intro S T
  have hCube (Z : A) : Z^3=Z*(Z*Z) := by noncomm_ring
  simp only [S,T,crossoverBCHCubic,ginibreBCHQuadratic,expProductCubicPolynomial,expCubicPolynomial,
    hCube,pow_two,add_mul,mul_add,sub_mul,mul_sub,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    smul_add,smul_sub,smul_smul,mul_assoc]
  module

private theorem norm_exp_crossoverBCHCubic_sub_polynomial_le
    (X Y : A) {r : ℝ} (hX : ‖X‖≤r) (hY : ‖Y‖≤r) (hr : r≤1/4) :
    ‖exp (crossoverBCHCubic X Y)-expProductCubicPolynomial X Y‖≤
      (256*Real.exp 1+64)*r^4 := by
  let S := X+Y
  let K := X*Y-Y*X
  let T := (1/2:ℝ) • K
  let C := (1/12:ℝ) • (X*K-K*X-(Y*K-K*Y))
  let Z := crossoverBCHCubic X Y
  let R := T+C
  have hZR : Z=S+R := by dsimp only [Z,crossoverBCHCubic,ginibreBCHQuadratic,S,R,T,C,K]; abel
  have hr₀ : 0≤r := (norm_nonneg X).trans hX
  have hr₁ : r≤1 := hr.trans (by norm_num)
  have hS : ‖S‖≤2*r := (norm_add_le _ _).trans ((add_le_add hX hY).trans_eq (by ring))
  have hT : ‖T‖≤r^2 := norm_ginibreBCHCommutator_le X Y hX hY
  have hK : ‖K‖≤2*r^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    calc
      _ ≤ r*r+r*r := by gcongr
      _ = _ := by ring
  have hC : ‖C‖≤r^3 := by
    dsimp only [C]
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/12)]
    have hh : ‖X*K-K*X-(Y*K-K*Y)‖≤8*r^3 := by
      have hx : ‖X*K‖≤r*(2*r^2) := (norm_mul_le _ _).trans (by gcongr)
      have hx' : ‖K*X‖≤(2*r^2)*r := (norm_mul_le _ _).trans (by gcongr)
      have hy : ‖Y*K‖≤r*(2*r^2) := (norm_mul_le _ _).trans (by gcongr)
      have hy' : ‖K*Y‖≤(2*r^2)*r := (norm_mul_le _ _).trans (by gcongr)
      exact (norm_sub_le _ _).trans ((add_le_add
        ((norm_sub_le _ _).trans (add_le_add hx hx')) ((norm_sub_le _ _).trans (add_le_add hy hy'))).trans_eq (by ring))
    nlinarith only [hh,pow_nonneg hr₀ 3]
  have h32 : r^3≤r^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr₁
  have h21 : r^2≤r := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ hr₀
  have hR : ‖R‖≤2*r^2 :=
    (norm_add_le _ _).trans ((add_le_add hT (hC.trans h32)).trans_eq (by ring))
  have hZ : ‖Z‖≤4*r := by
    rw [hZR]
    refine (norm_add_le _ _).trans ((add_le_add hS hR).trans ?_)
    linarith only [h21]
  have hRExp : ‖exp Z-expCubicPolynomial Z‖≤256*Real.exp 1*r^4 := by
    refine (norm_ginibreExp_sub_cubic_le Z (hZ.trans (by linarith only [hr]))).trans ?_
    calc
      _ ≤ Real.exp 1*(4*r)^4 := by gcongr
      _ = _ := by ring
  have hSq : ‖Z^2-(S^2+S*T+T*S)‖≤8*r^4 := by
    have hEq : Z^2-(S^2+S*T+T*S)=R^2+(S*C+C*S) := by
      rw [hZR]
      dsimp only [R]
      noncomm_ring
    rw [hEq]
    have hRR : ‖R^2‖≤(2*r^2)^2 := (norm_pow_le R 2).trans (by gcongr)
    have hSC : ‖S*C‖≤(2*r)*r^3 := (norm_mul_le _ _).trans (by gcongr)
    have hCS : ‖C*S‖≤r^3*(2*r) := (norm_mul_le _ _).trans (by gcongr)
    exact (norm_add_le _ _).trans ((add_le_add hRR ((norm_add_le _ _).trans
      (add_le_add hSC hCS))).trans_eq (by ring))
  have hCu : ‖Z^3-S^3‖≤56*r^4 := by
    have he : Z-S=R := by rw [hZR]; abel
    have hEq : Z^3-S^3=(Z-S)*Z^2+S*(Z-S)*Z+S^2*(Z-S) := by noncomm_ring
    rw [hEq,he]
    have hZ₂ : ‖Z^2‖≤(4*r)^2 := (norm_pow_le Z 2).trans (by gcongr)
    have hS₂ : ‖S^2‖≤(2*r)^2 := (norm_pow_le S 2).trans (by gcongr)
    have h₁ : ‖R*Z^2‖≤(2*r^2)*(4*r)^2 := (norm_mul_le _ _).trans (by gcongr)
    have h₂ : ‖S*R*Z‖≤(2*r)*(2*r^2)*(4*r) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (by gcongr))
        hZ (norm_nonneg _) (by positivity))
    have h₃ : ‖S^2*R‖≤(2*r)^2*(2*r^2) := (norm_mul_le _ _).trans (by gcongr)
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add h₁ h₂)) h₃).trans_eq (by ring))
  have hE : expCubicPolynomial Z-expProductCubicPolynomial X Y=
      (1/2:ℝ) • (Z^2-(S^2+S*T+T*S))+(1/6:ℝ) • (Z^3-S^3) := by
    rw [← crossoverBCHCubic_exponential_polynomial X Y]
    change (1+Z+(1/2:ℝ) • Z^2+(1/6:ℝ) • Z^3)-
      (1+Z+(1/2:ℝ) • (S^2+S*T+T*S)+(1/6:ℝ) • S^3)=_
    rw [smul_sub,smul_sub]
    abel
  have hP : ‖expCubicPolynomial Z-expProductCubicPolynomial X Y‖≤64*r^4 := by
    rw [hE]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),
      Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/6)]
    nlinarith only [hSq,hCu,pow_nonneg hr₀ 4]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (expCubicPolynomial Z) _).trans
    ((add_le_add hRExp hP).trans_eq (by ring))

theorem exists_norm_exp_mul_sub_exp_crossoverBCHCubic_le :
    ∃ C>0,∀ X Y : A,∀ r : ℝ,‖X‖≤r → ‖Y‖≤r → r≤1/4 →
      ‖exp X*exp Y-exp (crossoverBCHCubic X Y)‖≤C*r^4 := by
  refine ⟨((Real.exp 1+8)*Real.exp 1+6)+(256*Real.exp 1+64),by positivity,?_⟩
  intro X Y r hX hY hr
  let P := expProductCubicPolynomial X Y
  have h₁ := norm_expProduct_sub_cubicPolynomial_le X Y hX hY (hr.trans (by norm_num))
  have h₂ : ‖P-exp (crossoverBCHCubic X Y)‖≤(256*Real.exp 1+64)*r^4 := by
    rw [norm_sub_rev]
    exact norm_exp_crossoverBCHCubic_sub_polynomial_le X Y hX hY hr
  exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end NHBandPoisson
