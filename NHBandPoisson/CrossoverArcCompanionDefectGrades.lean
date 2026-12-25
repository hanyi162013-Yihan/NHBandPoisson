module

public import NHBandPoisson.CrossoverArcCompanionSpatialGrades
public import NHBandPoisson.CrossoverDefectRowRadius
public import NHBandPoisson.CrossoverDefectRowInterpolation
public import NHBandPoisson.CrossoverGradeSummation

/-! Factorial source grades for the weighted spatial companion survive
arbitrary defects supported on a prescribed set of base rows. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J⊕J

def crossoverArcCenteredCompanionFlatSourcePolynomial (x : Fin l→ℝ) (y : J→ℝ) (g a s : J→ℂ)
    (d₀ : ℂ) (D : Matrix I I ℂ) : ℂ[X] :=
  let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
  let Z := crossoverArcActualCanonicalSource b a s
  Polynomial.C ((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/d₀)*
    crossoverArcCenteredCompanionSourcePolynomial b y g D Z

theorem eval_one_crossoverArcCenteredCompanionFlatSourcePolynomial (x : Fin l→ℝ) (y : J→ℝ)
    (g a s : J→ℂ) (d₀ : ℂ) (D : Matrix I I ℂ) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    let Z := crossoverArcActualCanonicalSource b a s
    (crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s d₀ D).eval 1=
      ((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/d₀)*
        (crossoverArcCanonicalWeightedBorder b y g D Z).det := by
  intro b Z
  unfold crossoverArcCenteredCompanionFlatSourcePolynomial
  rw [Polynomial.eval_mul,Polynomial.eval_C,eval_one_crossoverArcCenteredCompanionSourcePolynomial]

theorem natDegree_crossoverArcCenteredCompanionFlatSourcePolynomial_le (x : Fin l→ℝ)
    (y : J→ℝ) (g a s : J→ℂ) (d₀ : ℂ) (D : Matrix I I ℂ) :
    (crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s d₀ D).natDegree≤2*(l+1)+2 := by
  unfold crossoverArcCenteredCompanionFlatSourcePolynomial crossoverArcCenteredCompanionSourcePolynomial
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_crossoverBorderedSourcePolynomial_le D _ _ _).trans_eq (by simp [two_mul])

set_option maxHeartbeats 3400000 in
theorem exists_norm_coeff_crossoverArcCenteredCompanionFlatSourcePolynomial_le
    {K C : ℝ} (hK : 0<K) (hC : 0≤C) :
    ∃ A>0, ∀ (l p : ℕ), 3≤l+1 →
      ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (g a s : Fin (l+1)→ℂ) (d₀ : ℂ)
      (D : Matrix (Fin (l+1)⊕Fin (l+1)) (Fin (l+1)⊕Fin (l+1)) ℂ),
      (∀ i,‖g i‖≤1) → ∀ {B S : ℝ}, (∀ i,‖a i‖≤B) → (∀ i,‖s i‖≤S) →
      IsUnit D.det → ‖D⁻¹‖≤K →
      (∀ i,(∑ j,‖D⁻¹ i j‖)≤C) → (∀ j,(∑ i,‖D⁻¹ i j‖)≤C) →
      ∀ Γ : ℝ, ‖D.det/d₀‖≤Real.exp Γ →
      ‖(crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s d₀ D).coeff p‖≤
        A*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+ginibreScalarDiagonalIntervalSupport p x)*
          (((4*C)*((l+1:ℕ):ℝ)*(S+4*B))^p/(p.factorial:ℝ)) := by
  let τ := (2*K)⁻¹
  let a₀ := 16*C*τ
  let A := 2*(3/2)^2*(1+a₀)^2/τ^2
  have hτ : 0<τ := inv_pos.mpr (mul_pos two_pos hK)
  have ha₀ : 0≤a₀ := mul_nonneg (mul_nonneg (by norm_num) hC) hτ.le
  refine ⟨A,by unfold A; positivity,?_⟩
  intro l p hl x y g a s d₀ D hg B S ha hs hD hInv hRow hCol Γ hRatio
  let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
  let Z := crossoverArcActualCanonicalSource b a s
  let J₀ := crossoverRankOnePhysicalReciprocalJacobian b
  let M₁ := ginibreScalarDiagonalIntervalSupport 1 x
  let Mₚ := ginibreScalarDiagonalIntervalSupport p x
  let F := 1+a₀*Real.exp M₁
  let H := (((4*C)*((l+1:ℕ):ℝ)*(S+4*B))^p/(p.factorial:ℝ))
  have hB : 0≤B := (norm_nonneg _).trans (ha 0)
  have hS : 0≤S := (norm_nonneg _).trans (hs 0)
  have hJ₀ : 0≤J₀ := crossoverRankOnePhysicalReciprocalJacobian_nonneg b
  have hJ : J₀≤Real.exp M₁ := (crossoverRankOnePhysicalNormals_le_exp_support x 0).2.2
  have hM : 0≤M₁ := (abs_nonneg _).trans (abs_crossoverCutHeight_sub_le x 0 0)
  have hF : F≤(1+a₀)*Real.exp M₁ := by
    unfold F
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp hM) le_rfl
  have hF₂ : F^2≤(1+a₀)^2*Real.exp M₁^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by unfold F; positivity) hF 2
  have hG := norm_coeff_crossoverArcCenteredCompanionSourcePolynomial_le (p:=p) hl x y g a s D hD
    hg ha hs hK hC hInv hRow hCol
  change ‖(crossoverArcCenteredCompanionSourcePolynomial b y g D Z).coeff p‖≤
      (2*(3/2)^2*‖D.det‖)*(F^2*Real.exp Mₚ)*H/τ^2 at hG
  unfold crossoverArcCenteredCompanionFlatSourcePolynomial
  rw [Polynomial.coeff_C_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hJ₀]
  calc
    _≤J₀/‖d₀‖*((2*(3/2)^2*‖D.det‖)*(F^2*Real.exp Mₚ)*H/τ^2) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _=(2*(3/2)^2/τ^2)*(‖D.det/d₀‖*J₀*F^2)*Real.exp Mₚ*H := by rw [norm_div]; ring
    _≤(2*(3/2)^2/τ^2)*(Real.exp Γ*Real.exp M₁*((1+a₀)^2*Real.exp M₁^2))*Real.exp Mₚ*H := by
      gcongr
    _=_ := by
      change _=A*Real.exp (Γ+3*M₁+Mₚ)*H
      unfold A
      rw [Real.exp_add,Real.exp_add,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      ring

set_option maxHeartbeats 4500000 in
theorem exists_norm_coeff_crossoverArcCenteredCompanionFlatSourcePolynomial_defects_le
    {C : ℝ} (hC : 0<C) :
    ∃ A>0, ∀ (l p : ℕ), 3≤l+1 →
      ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (g a s : Fin (l+1)→ℂ) (d₀ : ℂ)
      (D E : Matrix (Fin (l+1)⊕Fin (l+1)) (Fin (l+1)⊕Fin (l+1)) ℂ)
      (F : Finset (Fin (l+1)⊕Fin (l+1))),
      (∀ i,‖g i‖≤1) → ∀ {B S : ℝ}, (∀ i,‖a i‖≤B) → (∀ i,‖s i‖≤S) →
      IsUnit D.det →
      (∀ i,(∑ j,‖D⁻¹ i j‖)≤C) → (∀ j,(∑ i,‖D⁻¹ i j‖)≤C) →
      (∀ i∉F,∀ j,E i j=0) → ∀ Γ : ℝ, ‖D.det/d₀‖≤Real.exp Γ →
      ‖(crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s d₀ (D+E)).coeff p‖≤
        (A*2^F.card*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+ginibreScalarDiagonalIntervalSupport p x)*
          (((8*C)*((l+1:ℕ):ℝ)*(S+4*B))^p/(p.factorial:ℝ)))*
          (∏ i∈F, (1+(crossoverDefectRowRadius C F E i)⁻¹)) := by
  obtain ⟨A,hA,H⟩ := exists_norm_coeff_crossoverArcCenteredCompanionFlatSourcePolynomial_le
    (K:=2*C) (C:=2*C) (by positivity) (by positivity)
  refine ⟨A,hA,?_⟩
  intro l p hl x y g a s d₀ D E F hg B S ha hs hD hRow hCol hE Γ hRatio
  let I₀ := Fin (l+1)⊕Fin (l+1)
  let r := crossoverDefectRowRadius C F E
  let D₁ (w : I₀→ℂ) := D+Matrix.diagonal w*E
  let f (w : I₀→ℂ) := (crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s d₀ (D₁ w)).coeff p
  let G := (A*2^F.card*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
    ginibreScalarDiagonalIntervalSupport p x)*
      (((8*C)*((l+1:ℕ):ℝ)*(S+4*B))^p/(p.factorial:ℝ)))
  have hAff (i : I₀) (v : I₀→ℂ) : ∃ a b : ℂ, ∀ z, f (Function.update v i z)=a+z*b := by
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
    let Z := crossoverArcActualCanonicalSource b a s
    let W := crossoverArcGaugedSource y Z
    let N₀ := (crossoverArcCanonicalWeightedBorder b y g D Z).toBlocks₁₂
    let N₁ := (crossoverArcCanonicalWeightedBorder b y g D Z).toBlocks₂₁
    let c := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/d₀
    obtain ⟨u₀,u₁,h⟩ := crossoverBorderedSourcePolynomial_coeff_affine_row D E W N₀ N₁ p i v
    refine ⟨c*u₀,c*u₁,fun z ↦ ?_⟩
    unfold f crossoverArcCenteredCompanionFlatSourcePolynomial crossoverArcCenteredCompanionSourcePolynomial
      crossoverArcCanonicalWeightedBorder
    dsimp only
    simp only [Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Polynomial.coeff_C_mul]
    change c*(crossoverBorderedSourcePolynomial (D₁ (Function.update v i z)) W N₀ N₁).coeff p=_
    rw [show D₁ (Function.update v i z)=D+Matrix.diagonal (Function.update v i z)*E from rfl,h z]
    ring
  have hCircle (w : I₀→ℂ) (hw : ∀ i∈F, ‖w i‖=r i) : ‖f w‖≤G := by
    obtain ⟨hDW,hInv,hRW,hCW,hDet⟩ :=
      crossoverDefectRowPerturbation_sums_le D E F hD hC hRow hCol hE w hw
    let γ := Γ+(F.card:ℝ)*Real.log 2
    have hExpo : Real.exp ((F.card:ℝ)*Real.log 2)=2^F.card := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    have hRatioW : ‖(D₁ w).det/d₀‖≤Real.exp γ := by
      unfold γ
      rw [norm_div,Real.exp_add,hExpo]
      refine ((div_le_div_of_nonneg_right hDet (norm_nonneg d₀)).trans_eq
        (mul_div_assoc _ _ _)).trans ?_
      rw [← norm_div,mul_comm (Real.exp Γ)]
      exact mul_le_mul_of_nonneg_left hRatio (by positivity)
    have h := H l p hl x y g a s d₀ (D₁ w) hg ha hs hDW hInv hRW hCW γ hRatioW
    refine h.trans_eq ?_
    unfold G γ
    rw [show 4*(2*C)=8*C by ring,
      show Γ+(F.card:ℝ)*Real.log 2+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x=
        ((F.card:ℝ)*Real.log 2)+(Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x) by ring,
      Real.exp_add,hExpo]
    ring
  let v : I₀→ℂ := fun _ ↦ 1
  have h := norm_separately_affine_le_prod f hAff F r
    (crossoverDefectRowRadius_pos hC F E) v (fun _ _ ↦ rfl) (fun w hw _ ↦ hCircle w hw)
  have hD₁ : D₁ v=D+E := by
    have hI : Matrix.diagonal v=1 := by
      ext i j
      by_cases h : i=j <;> simp [v,Matrix.one_apply,h]
    unfold D₁
    rw [hI,Matrix.one_mul]
  change ‖(crossoverArcCenteredCompanionFlatSourcePolynomial x y g a s d₀ (D₁ v)).coeff p‖≤_ at h
  rwa [hD₁] at h

end NHBandPoisson
