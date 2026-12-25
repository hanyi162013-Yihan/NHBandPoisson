module

public import NHBandPoisson.GinibreBridgeConvolution
public import NHBandPoisson.CrossoverCompactCoupledStepEnergy
public import NHBandPoisson.CrossoverCompactCubicNormalization
public import NHBandPoisson.GinibreBCHExponential

/-! Contractive compact step products admit a quadratic remainder bound
whose constant is uniform in the number of steps. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem norm_orderedFinProduct_sub_linear_le {G A : Type*} [Group G] [NormedRing A]
    (ρ : G→*A) {n : ℕ} (u : Fin n→G) (a : Fin n→A) (b : Fin n→ℝ)
    {K : ℝ} (hK : 0≤K) (hρ : ∀ g,‖ρ g‖≤1)
    (hb : ∀ i,0≤b i) (ha : ∀ i,‖a i‖≤b i)
    (hd : ∀ i,‖ρ (u i)-1‖≤K*b i) (hr : ∀ i,‖ρ (u i)-1-a i‖≤K*(b i)^2) :
    ‖ρ (ginibreOrderedFinProduct u)-1-∑ i,a i‖≤K*(∑ i,b i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let v (i : Fin n) := u i.succ
    let c := ∑ i : Fin n,a i.succ
    let d := ∑ i : Fin n,b i.succ
    let U := ρ (u 0)
    let V := ρ (ginibreOrderedFinProduct v)
    have hd₀ : 0≤d := Finset.sum_nonneg fun i _ ↦ hb i.succ
    have hTail : ‖V-1-c‖≤K*d^2 :=
      ih v (fun i ↦ a i.succ) (fun i ↦ b i.succ) (fun i ↦ hb i.succ)
        (fun i ↦ ha i.succ) (fun i ↦ hd i.succ) (fun i ↦ hr i.succ)
    have hSum : ‖c‖≤d := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ha i.succ)
    rw [ginibreOrderedFinProduct_succ,map_mul,Fin.sum_univ_succ,Fin.sum_univ_succ]
    change ‖U*V-1-(a 0+c)‖≤K*(b 0+d)^2
    have hEq : U*V-1-(a 0+c)=U*(V-1-c)+(U-1-a 0)+(U-1)*c := by
      simp only [mul_sub,sub_mul,one_mul,mul_one]
      abel
    rw [hEq]
    calc
      _ ≤ ‖U*(V-1-c)‖+‖U-1-a 0‖+‖(U-1)*c‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ K*d^2+K*(b 0)^2+K*b 0*d := by
        have hFirst : ‖U*(V-1-c)‖≤K*d^2 := (norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hρ _)).trans hTail)
        have hLast : ‖(U-1)*c‖≤K*b 0*d := (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_right (hd 0) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hSum (mul_nonneg hK (hb 0))))
        exact add_le_add (add_le_add hFirst (hr 0)) hLast
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg hK (hb 0)) hd₀]

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)

set_option maxHeartbeats 5000000 in
theorem l2_norm_le_sqrt_ginibreHilbertSchmidtSq (A : M) :
    ‖A‖≤Real.sqrt (ginibreHilbertSchmidtSq A) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖(EuclideanSpace.equiv (Fin k) ℂ).symm (Matrix.mulVec A x)‖≤
    Real.sqrt (ginibreHilbertSchmidtSq A)*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _),
    EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,ginibreHilbertSchmidtSq_eq_sum,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change ‖∑ j,A i j*x j‖^2≤(∑ j,‖A i j‖^2)*(∑ j,‖x j‖^2)
  have hSum : ‖∑ j,A i j*x j‖≤∑ j,‖A i j‖*‖x j‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ A i j*x j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hSum 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖))

theorem norm_crossoverCompactGaussianStepLog_l2_le_sqrt_energy {t : ℝ} (ht : 0<t)
    (x : Fin k×Fin k→ℝ) :
    ‖crossoverCompactGaussianStepLog t x‖≤Real.sqrt (t*∑ p,x p^2) := by
  refine (l2_norm_le_sqrt_ginibreHilbertSchmidtSq _).trans_eq ?_
  rw [crossoverCompactGaussianStepLog,ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht]

private theorem norm_compactGaussianStep_sub_one_le_sqrt_energy {t : ℝ} (ht : 0<t)
    (x : Fin k×Fin k→ℝ) :
    ‖(ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)).val-1‖≤
      Real.sqrt (t*∑ p,x p^2) := by
  let u := ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)
  refine (l2_norm_le_sqrt_ginibreHilbertSchmidtSq (u.val-1)).trans ?_
  exact Real.sqrt_le_sqrt (ginibreAngularStepEnergy_crossoverCompactGaussianStep_le ht x)

private theorem norm_compactGaussianStep_sub_linear_le [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) (x : Fin k×Fin k→ℝ) :
    ‖(ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)).val-1-
      Complex.I • crossoverCompactGaussianStepLog t x‖≤
        (Real.exp 1+2)*(Real.sqrt (t*∑ p,x p^2))^2 := by
  let b := Real.sqrt (t*∑ p,x p^2)
  let T := Complex.I • crossoverCompactGaussianStepLog t x
  let u := ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)
  have hu : u.val=ginibreMatrixExponential T := by
    rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
    rfl
  have hT : ‖T‖≤b := by
    rw [show T=Complex.I • crossoverCompactGaussianStepLog t x from rfl,norm_smul,
      Complex.norm_I,one_mul]
    exact norm_crossoverCompactGaussianStepLog_l2_le_sqrt_energy ht x
  change ‖u.val-1-T‖≤(Real.exp 1+2)*b^2
  by_cases h : b≤1
  · rw [hu]
    exact norm_ginibreExp_sub_one_sub_le T hT h
  · have hb : 1≤b := (lt_of_not_ge h).le
    calc
      _ ≤ ‖u.val-1‖+‖T‖ := norm_sub_le _ _
      _ ≤ b+b := add_le_add (norm_compactGaussianStep_sub_one_le_sqrt_energy ht x) hT
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0≤b from Real.sqrt_nonneg _),
          mul_nonneg (Real.exp_nonneg (1:ℝ)) (sq_nonneg b)]

theorem norm_compactGaussianBlockProduct_sub_linear_le {n : ℕ} [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) (x : Fin n→Fin k×Fin k→ℝ) :
    let u i := ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t (x i))
    let a i := Complex.I • crossoverCompactGaussianStepLog t (x i)
    let b i := Real.sqrt (t*∑ p,x i p^2)
    ‖(ginibreOrderedFinProduct u).val-1-∑ i,a i‖≤(Real.exp 1+2)*(∑ i,b i)^2 := by
  intro u a b
  let ρ : G→*M := (ComplexUnitary (Fin k)).subtype
  have hρ (g : G) : ‖ρ g‖≤1 := (CStarRing.norm_coe_unitary g).le
  have hb (i : Fin n) : 0≤b i := Real.sqrt_nonneg _
  have hK : 1≤Real.exp 1+2 := by linarith only [Real.exp_nonneg (1:ℝ)]
  have ha (i : Fin n) : ‖a i‖≤b i := by
    dsimp only [a]
    rw [norm_smul,Complex.norm_I,one_mul]
    exact norm_crossoverCompactGaussianStepLog_l2_le_sqrt_energy ht (x i)
  have hd (i : Fin n) : ‖ρ (u i)-1‖≤(Real.exp 1+2)*b i :=
    (norm_compactGaussianStep_sub_one_le_sqrt_energy ht (x i)).trans
      (le_mul_of_one_le_left (hb i) hK)
  exact norm_orderedFinProduct_sub_linear_le ρ u a b (zero_le_one.trans hK) hρ hb ha hd
    (fun i ↦ norm_compactGaussianStep_sub_linear_le ht (x i))

theorem norm_compactGaussianBlockProduct_sub_one_le {n : ℕ} [Nonempty (Fin k)]
    {t : ℝ} (ht : 0<t) (x : Fin n→Fin k×Fin k→ℝ) :
    let u i := ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t (x i))
    ‖(ginibreOrderedFinProduct u).val-1‖≤∑ i,Real.sqrt (t*∑ p,x i p^2) := by
  intro u
  induction n with
  | zero => simp
  | succ n ih =>
    let v (i : Fin n) := u i.succ
    let U := (u 0).val
    let V := (ginibreOrderedFinProduct v).val
    rw [ginibreOrderedFinProduct_succ,Fin.sum_univ_succ]
    change ‖U*V-1‖≤_
    have hEq : U*V-1=U*(V-1)+(U-1) := by simp only [mul_sub,mul_one]; abel
    rw [hEq]
    have hU : ‖U‖=1 := CStarRing.norm_coe_unitary (u 0)
    have hTail : ‖V-1‖≤∑ i : Fin n,Real.sqrt (t*∑ p,x i.succ p^2) :=
      ih (fun i ↦ x i.succ)
    refine (norm_add_le _ _).trans ?_
    have hFirst : ‖U*(V-1)‖≤∑ i : Fin n,Real.sqrt (t*∑ p,x i.succ p^2) := by
      refine (norm_mul_le _ _).trans ?_
      rw [hU,one_mul]
      exact hTail
    rw [add_comm]
    exact add_le_add (norm_compactGaussianStep_sub_one_le_sqrt_energy ht (x 0)) hFirst

end NHBandPoisson
