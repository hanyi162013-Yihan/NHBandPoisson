module

public import NHBandPoisson.CrossoverRankOneRegularCoefficientMatrix
public import NHBandPoisson.CrossoverPeriodicQuadraticDeterminant

/-! The second-order expansion of the actual rank-one determinant at
the leading regular radial means, uniform in the ring length. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneRegularLinearMatrix (a : ℂ) (b y : J → ℝ) :=
  crossoverRankOneRegularCoefficientMatrix l (fun i ↦
    crossoverRankOneRegularLinearCoefficients a (crossoverRankOneLocalIncrement b y i))

def crossoverRankOneRegularQuadraticMatrix (a : ℂ) (b y : J → ℝ) :=
  crossoverRankOneRegularCoefficientMatrix l (fun i ↦
    crossoverRankOneRegularQuadraticCoefficients a (crossoverRankOneLocalIncrement b y i))

theorem sum_sq_norm_crossoverRankOneLocalIncrement_le (b y : J → ℝ) :
    (∑ i, ‖crossoverRankOneLocalIncrement b y i‖^2)≤3*(∑ i, ((b i)^2+(y i)^2)) := by
  let d (i : J) := crossoverRankOneLocalIncrement b y i
  have h (i : J) : ‖d i‖^2≤∑ j : Fin 5, (d i j)^2 := by
    let q := ∑ j : Fin 5, (d i j)^2
    have hq : 0≤q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm : ‖d i‖≤Real.sqrt q :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ by
        apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt hq,Real.norm_eq_abs,sq_abs]
        exact Finset.single_le_sum (f:=fun j ↦ (d i j)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm).trans_eq (Real.sq_sqrt hq)
  have hNext : (∑ i, (b (finRotate (l+1) i))^2)=∑ i, (b i)^2 :=
    Equiv.sum_comp (finRotate (l+1)) (fun i ↦ (b i)^2)
  have hPrev (v : J → ℝ) : (∑ i, (v ((finRotate (l+1)).symm i))^2)=∑ i, (v i)^2 :=
    Equiv.sum_comp (finRotate (l+1)).symm (fun i ↦ (v i)^2)
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  have hExpand (i : J) : (∑ j, (d i j)^2)=
      (b ((finRotate (l+1)).symm i))^2+((b i)^2+((b (finRotate (l+1) i))^2+
        ((y ((finRotate (l+1)).symm i))^2+(y i)^2))) := by
    simp only [d,crossoverRankOneLocalIncrement,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  simp only [hExpand,Finset.sum_add_distrib,hNext,hPrev]
  nlinarith only [Finset.sum_nonneg (s:=Finset.univ) (f:=fun i ↦ (y i)^2) (fun _ _ ↦ sq_nonneg _)]

set_option maxHeartbeats 2200000 in
theorem exists_crossoverRankOneRegularQuadraticDeterminant {δ : ℝ} (hδ : 0<δ) :
    ∃ C ε : ℝ, 0≤C ∧ 0<ε ∧ ∀ (n : ℕ) (_ : 3≤n+1) (a : ℂ), δ≤1-‖a‖^2 →
      ∀ (b y : Fin (n+1) → ℝ) {ρ : ℝ}, 0≤ρ → ρ≤ε →
        (∀ i, |b i|≤ρ ∧ |y i|≤ρ) →
      let D₀ := ginibreFlatAugmentedSiteEdge (n+1) a
      let B := crossoverRankOneRegularLinearMatrix a b y
      let Q := crossoverRankOneRegularQuadraticMatrix a b y
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a
      ∃ z : ℂ, D.det=D₀.det*Complex.exp z ∧
        ‖z-((D₀⁻¹*(B+Q)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2)‖≤
          C*ρ*(∑ i, ((b i)^2+(y i)^2)) := by
  obtain ⟨C₁,hC₁,H₁⟩ := exists_crossoverRankOneRegularTaylorCoefficients_norm_le
  obtain ⟨C₂,hC₂,H₂⟩ := exists_crossoverRankOneRegularCoefficients_quadratic_error_le
  let K := 1+(2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let G := max C₁ C₂
  let T := 27*G
  let ε := min 1 ((12*K*T)⁻¹)
  have hK : 0<K := by unfold K; positivity
  have hG : 0<G := zero_lt_one.trans_le (hC₁.trans (le_max_left _ _))
  have hT : 0<T := by unfold T; positivity
  let C := 144*(K*T)^3+12*(K*T)+16*(K*T)^2
  have hC : 0≤C := by unfold C; positivity
  refine ⟨3*C,ε,by positivity,by unfold ε; positivity,?_⟩
  intro n hn a ha b y ρ hρ hερ hb D₀ B₀ Q₀ D
  have ha' : ‖a‖≤1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by nlinarith only [ha,hδ])
  have hρ₁ : ρ≤1 := hερ.trans (min_le_left _ _)
  let v (i : Fin (n+1)) := crossoverRankOneLocalIncrement b y i
  let w (i : Fin (n+1)) := ‖v i‖
  have hw (i) : 0≤w i ∧ w i≤ρ := ⟨norm_nonneg _,(pi_norm_le_iff_of_nonneg hρ).mpr fun j ↦ by
    rw [Real.norm_eq_abs]
    fin_cases j
    · exact (hb _).1
    · exact (hb _).1
    · exact (hb _).1
    · exact (hb _).2
    · exact (hb _).2⟩
  let f₁ (i) := crossoverRankOneRegularLinearCoefficients a (v i)
  let f₂ (i) := crossoverRankOneRegularQuadraticCoefficients a (v i)
  let f₃ (i) := crossoverRankOneRegularCoefficients (a,v i)-
    crossoverLocalQuadraticTaylor crossoverRankOneRegularCoefficients (a,0) (0,v i)
  let f₀ (_ : Fin (n+1)) := crossoverRankOneRegularCoefficients (a,0)
  let M := crossoverRankOneRegularCoefficientMatrix n
  let R₀ := M f₃
  have hsum : D=D₀+B₀+Q₀+R₀ := by
    unfold D
    rw [crossoverRankOneRegularSiteEdge_eq_coefficients hn a b y]
    change M (fun i ↦ crossoverRankOneRegularCoefficients (a,v i))=D₀+M f₁+M f₂+M f₃
    have hFlat : M f₀=D₀ := crossoverRankOneRegularCoefficients_zero_eq_flat hn a ha'
    rw [← hFlat,← map_add,← map_add,← map_add]
    congr 1
    funext i
    change crossoverRankOneRegularCoefficients (a,v i)=f₀ i+f₁ i+f₂ i+f₃ i
    unfold f₀ f₁ f₂ f₃ crossoverLocalQuadraticTaylor crossoverRankOneRegularLinearCoefficients
      crossoverRankOneRegularQuadraticCoefficients
    abel
  have h₁ (i) : ‖f₁ i‖≤G*w i :=
    ((H₁ a (v i) ha').1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i).1)
  have h₂ (i) : ‖f₂ i‖≤G*(w i)^2 :=
    ((H₁ a (v i) ha').2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have h₃ (i) : ‖f₃ i‖≤G*(w i)^3 :=
    (H₂ a (v i) ha' ((hw i).2.trans hρ₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by have := (hw i).1; positivity))
  have h₃₂ (i) : ‖f₃ i‖≤G*(w i)^2 := by
    refine (h₃ i).trans (mul_le_mul_of_nonneg_left ?_ hG.le)
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) ((hw i).2.trans hρ₁)
  have h₂₃ (i) : ‖(f₂+f₃) i‖≤2*G*(w i)^2 := by
    exact ((norm_add_le _ _).trans (add_le_add (h₂ i) (h₃₂ i))).trans_eq (by ring)
  have h₁₂₃ (i) : ‖(f₁+f₂+f₃) i‖≤3*G*w i := by
    change ‖f₁ i+f₂ i+f₃ i‖≤_
    rw [add_assoc]
    refine ((norm_add_le _ _).trans (add_le_add (h₁ i) (h₂₃ i))).trans ?_
    have h := mul_le_of_le_one_left (hw i).1 ((hw i).2.trans hρ₁)
    rw [← pow_two] at h
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq (by ring)
  let e := crossoverRankOneSpatialEquiv n
  let A := D₀.submatrix e e
  let B := B₀.submatrix e e
  let Q := Q₀.submatrix e e
  let R := R₀.submatrix e e
  have hBR : Q+R=(M (f₂+f₃)).submatrix e e := by
    rw [map_add]
    rfl
  have hAll : B+Q+R=(M (f₁+f₂+f₃)).submatrix e e := by
    rw [map_add,map_add]
    rfl
  obtain ⟨hA₀,hA₁⟩ := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le n a hδ ha
  have hA : IsUnit A.det := by rwa [show A.det=D₀.det from Matrix.det_submatrix_equiv_self e D₀]
  have hInv : ‖A⁻¹‖≤K := by
    change ‖(D₀.submatrix e e)⁻¹‖≤K
    rw [Matrix.inv_submatrix_equiv,ginibreL2OperatorNorm_submatrix_equiv]
    exact hA₁.trans (by unfold K; linarith)
  have hSmall : K*(6*T*ρ)≤1/2 := by
    calc
      _ ≤ K*(6*T*(12*K*T)⁻¹) := by
        gcongr
        exact hερ.trans (min_le_right _ _)
      _ = _ := by field_simp [hK.ne',hT.ne'] <;> norm_num
  have hBand := crossoverRankOneRegularCoefficientMatrix_banded (l:=n)
  have hEntry := norm_crossoverRankOneRegularCoefficientMatrix_entry_le (l:=n)
  obtain ⟨z,hz,hErr⟩ := exists_crossoverPeriodicQuadraticDeterminant A B Q R hA w hK.le hT.le hρ
    hw hInv hSmall (hAll ▸ hBand _) (hBand f₁) (hBR ▸ hBand _) (hBand f₃)
    (fun i j ↦ by
      rw [hAll]
      exact ((hEntry _ i j).trans (mul_le_mul_of_nonneg_left (h₁₂₃ i.1) (by norm_num))).trans_eq (by unfold T; ring))
    (fun i j ↦ (hEntry _ i j).trans
      ((mul_le_mul_of_nonneg_left (h₁ i.1) (by norm_num)).trans
        (by unfold T; nlinarith only [mul_nonneg hG.le (hw i.1).1])))
    (fun i j ↦ by
      rw [hBR]
      exact ((hEntry _ i j).trans (mul_le_mul_of_nonneg_left (h₂₃ i.1) (by norm_num))).trans
        (by unfold T; nlinarith only [mul_nonneg hG.le (sq_nonneg (w i.1))]))
    (fun i j ↦ (hEntry _ i j).trans
      ((mul_le_mul_of_nonneg_left (h₃ i.1) (by norm_num)).trans
        (by unfold T; nlinarith only [mul_nonneg hG.le (pow_nonneg (hw i.1).1 3)])))
  refine ⟨z,?_,?_⟩
  · have hED : A+B+Q+R=D.submatrix e e := by rw [hsum]; rfl
    rw [hED,Matrix.det_submatrix_equiv_self,show A.det=D₀.det from Matrix.det_submatrix_equiv_self e D₀] at hz
    exact hz
  · have hTrace : (A⁻¹*(B+Q)).trace=(D₀⁻¹*(B₀+Q₀)).trace := by
      change (((D₀.submatrix e e)⁻¹)*((B₀+Q₀).submatrix e e)).trace=_
      rw [Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
    have hTrace₂ : ((A⁻¹*B)*(A⁻¹*B)).trace=((D₀⁻¹*B₀)*(D₀⁻¹*B₀)).trace := by
      change (((D₀.submatrix e e)⁻¹*B₀.submatrix e e)*((D₀.submatrix e e)⁻¹*B₀.submatrix e e)).trace=_
      simp only [Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_ginibre_submatrix_equiv]
    rw [hTrace,hTrace₂] at hErr
    exact hErr.trans ((mul_le_mul_of_nonneg_left (sum_sq_norm_crossoverRankOneLocalIncrement_le b y)
      (mul_nonneg hC hρ)).trans_eq (by ring))

end NHBandPoisson
