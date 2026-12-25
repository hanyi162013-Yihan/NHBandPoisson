module

public import NHBandPoisson.CrossoverWickBlockCharacteristic
public import NHBandPoisson.CrossoverUnitaryBlockLinearization
public import NHBandPoisson.CrossoverUnitaryRepresentationTaylor
public import NHBandPoisson.GinibreClosedHaarHeightReadout

/-! The centered Wick mark and the ordered unitary product in a
fixed Gaussian block satisfy a quantitative characteristic covariance bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin n×(Fin k×Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverGaussianUnitaryBlock (t : ℝ) (x : I→ℝ) : ComplexUnitary (Fin k) :=
  ginibreOrderedFinProduct (fun i : Fin n ↦
    ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t (fun p ↦ x (i,p))))

theorem continuous_crossoverGaussianUnitaryBlock (t : ℝ) :
    Continuous (crossoverGaussianUnitaryBlock (k:=k) (n:=n) t) := by
  exact (continuous_ginibreOrderedFinProduct n).comp (continuous_pi fun i ↦
    (continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates t)).comp
      (continuous_pi fun p ↦ continuous_apply (i,p)))

private def crossoverGaussianUnitaryBlockLinear (t : ℝ) : (I→ℝ)→L[ℝ] M :=
  let S : (I→ℝ)→ₗ[ℝ] M :=
    { toFun := fun x ↦ ∑ i : Fin n,Complex.I • (Real.sqrt t •
        crossoverCompactFrobeniusCoordinates k (fun p ↦ x (i,p)))
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change Complex.I • (Real.sqrt t • crossoverCompactFrobeniusCoordinates k
          ((fun p ↦ x (i,p)) + (fun p ↦ y (i,p))))=_
        rw [map_add,smul_add,smul_add]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply,Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change Complex.I • (Real.sqrt t • crossoverCompactFrobeniusCoordinates k
          (r • (fun p ↦ x (i,p))))=_
        rw [map_smul,smul_comm (Real.sqrt t) r,smul_comm Complex.I r] }
  S.toContinuousLinearMap

private theorem crossoverGaussianUnitaryBlockLinear_apply (t : ℝ) (x : I→ℝ) :
    crossoverGaussianUnitaryBlockLinear t x =
      ∑ i : Fin n,Complex.I • crossoverCompactGaussianStepLog t (fun p ↦ x (i,p)) := by
  simp only [crossoverCompactGaussianStepLog_eq]
  rfl

theorem sqrt_sum_sq_le_sum_abs {J : Type*} [Fintype J] (x : J→ℝ) :
    Real.sqrt (∑ j,x j^2)≤∑ j,|x j| := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _),?_⟩
  calc
    _ ≤ ∑ j,|x j| * (∑ i,|x i|) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs,pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ j)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,pow_two]

set_option maxHeartbeats 11000000 in
theorem exists_norm_integral_crossoverCompactWickUnitaryRepresentationBlock_covariance_le
    [Nonempty (Fin k)] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ : ComplexUnitary (Fin k)→*ComplexUnitary J) (hρ : CrossoverUnitaryTaylorBound ρ)
    {K : Type*} (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let w := crossoverWickBlockPolynomial B u c
    ∃ R>0,∀ {t α : ℝ},0<t → t≤1 →
      let f x := Complex.exp (Complex.I*(↑(α*w x):ℂ))
      let V x := (ρ (crossoverGaussianUnitaryBlock t x)).val
      ‖(∫ x,f x • V x ∂μ)-(∫ x,f x ∂μ) • (∫ x,V x ∂μ)‖≤
        R*(|α| * t+α^2*Real.sqrt t) := by
  intro μ w
  obtain ⟨hρc,D,Kρ,hKρ,hRρ⟩ := hρ
  let C₀ := Real.exp 1+2
  have hC₀ : 0≤C₀ := by unfold C₀; positivity
  let C := Kρ+‖D‖*C₀+‖D‖
  have hC : 0≤C := by unfold C; positivity
  obtain ⟨R,hR,hCov⟩ :=
    exists_norm_integral_crossoverWickBlock_characteristic_covariance_le
      (E:=Matrix J J ℂ) B u c hC
  refine ⟨R,hR,?_⟩
  intro t α ht ht₁ f V
  let U (x : I→ℝ) := crossoverGaussianUnitaryBlock t x
  let E := crossoverGaussianUnitaryBlockLinear (k:=k) (n:=n) t
  have hVnorm (x : I→ℝ) : ‖V x‖≤1 := (CStarRing.norm_coe_unitary (ρ (U x))).le
  have hVcont : Continuous V :=
    continuous_subtype_val.comp (hρc.comp (continuous_crossoverGaussianUnitaryBlock t))
  have hV : Integrable V μ := (integrable_const (1:ℝ)).mono'
    hVcont.aestronglyMeasurable (ae_of_all _ hVnorm)
  let Q (x : I→ℝ) := ∑ i : Fin n,Real.sqrt (t*∑ p : Fin k×Fin k,x (i,p)^2)
  let A (x : I→ℝ) := ∑ p,|x p|
  have hQ₀ (x : I→ℝ) : 0≤Q x := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hA₀ (x : I→ℝ) : 0≤A x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQ (x : I→ℝ) : Q x≤Real.sqrt t*A x := by
    unfold Q A
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [Real.sqrt_mul ht.le]
      exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum_abs _) (Real.sqrt_nonneg _)
  have hE (x : I→ℝ) : ‖E x‖≤Q x := by
    rw [show E x=crossoverGaussianUnitaryBlockLinear t x from rfl,crossoverGaussianUnitaryBlockLinear_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul,Complex.norm_I,one_mul]
    exact norm_crossoverCompactGaussianStepLog_l2_le_sqrt_energy ht (fun p ↦ x (i,p))
  have hU (x : I→ℝ) : ‖(U x).val-1‖≤Q x :=
    norm_compactGaussianBlockProduct_sub_one_le ht (fun i p ↦ x (i,p))
  have hU' (x : I→ℝ) : ‖(U x).val-1-E x‖≤C₀*(Q x)^2 := by
    rw [show E x=crossoverGaussianUnitaryBlockLinear t x from rfl,crossoverGaussianUnitaryBlockLinear_apply]
    exact norm_compactGaussianBlockProduct_sub_linear_le ht (fun i p ↦ x (i,p))
  let J₀ := D.comp E
  have hD (x : I→ℝ) : ‖J₀ x‖≤Real.sqrt t*C*A x := by
    have hDC : ‖D‖≤C := by unfold C; linarith only [add_nonneg hKρ (mul_nonneg (norm_nonneg D) hC₀)]
    change ‖D (E x)‖≤_
    calc
      _ ≤ ‖D‖*‖E x‖ := D.le_opNorm _
      _ ≤ C*(Real.sqrt t*A x) := mul_le_mul hDC ((hE x).trans (hQ x)) (norm_nonneg _) hC
      _ = _ := by ring
  have hTail (x : I→ℝ) : ‖V x-1-J₀ x‖≤t*C*(A x)^2 := by
    let X := (U x).val-1
    have hEq : V x-1-J₀ x=V x-1-D X+D (X-E x) := by
      simp only [J₀,ContinuousLinearMap.comp_apply,map_sub]
      abel
    rw [hEq]
    have h₁ : ‖V x-1-D X‖≤Kρ*(Q x)^2 := (hRρ (U x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hU x) 2) hKρ)
    have h₂ : ‖D (X-E x)‖≤‖D‖*(C₀*(Q x)^2) :=
      (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU' x) (norm_nonneg _))
    have hC' : Kρ+‖D‖*C₀≤C := le_add_of_nonneg_right (norm_nonneg _)
    calc
      _ ≤ Kρ*(Q x)^2+‖D‖*(C₀*(Q x)^2) := (norm_add_le _ _).trans (add_le_add h₁ h₂)
      _ = (Kρ+‖D‖*C₀)*(Q x)^2 := by ring
      _ ≤ C*(Real.sqrt t*A x)^2 :=
        mul_le_mul hC' (pow_le_pow_left₀ (hQ₀ x) (hQ x) 2) (sq_nonneg _) hC
      _ = _ := by rw [mul_pow,Real.sq_sqrt ht.le]; ring
  exact hCov ht ht₁ V J₀ 1 hV hD hTail

theorem exists_norm_integral_crossoverCompactWickUnitaryBlock_covariance_le
    [Nonempty (Fin k)] {K : Type*} (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let w := crossoverWickBlockPolynomial B u c
    ∃ R>0,∀ {t α : ℝ},0<t → t≤1 →
      let f x := Complex.exp (Complex.I*(↑(α*w x):ℂ))
      let V x := (crossoverGaussianUnitaryBlock t x).val
      ‖(∫ x,f x • V x ∂μ)-(∫ x,f x ∂μ) • (∫ x,V x ∂μ)‖≤
        R*(|α| * t+α^2*Real.sqrt t) :=
  exists_norm_integral_crossoverCompactWickUnitaryRepresentationBlock_covariance_le
    (MonoidHom.id _) crossoverUnitaryTaylorBound_id B u c

end NHBandPoisson
