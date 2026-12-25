module

public import NHBandPoisson.CrossoverRegularOperatorNorm
public import NHBandPoisson.CrossoverRankOneChartFrames

/-! The rank-one regular operator is uniformly close to the flat
site-edge operator when its local increments are uniformly small. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "U" => ComplexUnitary (Fin 1)
local notation "T" => (J × X) ⊕ (J × X)

def crossoverRankOneTensorEquiv (l : ℕ) :
    (Fin (l+1) ⊕ Fin (l+1)) ≃ (Fin (l+1) ⊕ Fin (l+1)) × X where
  toFun i := (i,(0,0))
  invFun i := i.1
  left_inv i := rfl
  right_inv i := Prod.ext rfl (Subsingleton.elim _ _)

def crossoverRankOneSiteEdgeEquiv (l : ℕ) :
    (Fin (l+1) ⊕ Fin (l+1)) ≃ ((Fin (l+1) × X) ⊕ (Fin (l+1) × X)) :=
  (crossoverRankOneTensorEquiv l).trans (ginibreRingAugmentedTensorEquiv l 1)

theorem crossoverRankOneSiteEdgeEquiv_flat (l : ℕ) (a : ℂ) :
    (ginibreRingGaugedAugmentedFlat l 1 a).submatrix (crossoverRankOneSiteEdgeEquiv l)
      (crossoverRankOneSiteEdgeEquiv l) = ginibreFlatAugmentedSiteEdge (l+1) a := by
  change (ginibreRingGaugedAugmentedFlat l 1 a).submatrix
    (ginibreRingAugmentedTensorEquiv l 1 ∘ crossoverRankOneTensorEquiv l)
    (ginibreRingAugmentedTensorEquiv l 1 ∘ crossoverRankOneTensorEquiv l) = _
  rw [← Matrix.submatrix_submatrix]
  have h := ginibreRingGaugedAugmented_flat (l:=l) a (1:U)
  change (ginibreRingGaugedAugmentedFlat l 1 a).submatrix (ginibreRingAugmentedTensorEquiv l 1)
    (ginibreRingAugmentedTensorEquiv l 1)=_ at h
  rw [h]
  ext i j
  simp only [Matrix.submatrix_apply,crossoverRankOneTensorEquiv,Equiv.coe_fn_mk,Matrix.kronecker_apply,
    Matrix.one_apply_eq,mul_one]

def crossoverRankOneRegularSiteEdge (b y : J → ℝ) (R : J → ℂ) (a : ℂ) :
    Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  (crossoverRankOneLocalGauged b y R a).submatrix (crossoverRankOneSiteEdgeEquiv l) (crossoverRankOneSiteEdgeEquiv l)

theorem norm_crossoverRankOneRegular_exp_sub_one_le {z : ℂ} {r : ℝ} (hr : r≤1) (hz : ‖z‖≤r) :
    ‖Complex.exp z-1‖≤3*r := by
  have h : ‖Complex.exp z-1‖≤‖z‖*Real.exp ‖z‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  refine h.trans ((mul_le_mul hz ((Real.exp_le_exp.mpr (hz.trans hr)).trans Real.exp_one_lt_three.le)
    (Real.exp_nonneg _) ((norm_nonneg _).trans hz)).trans_eq ?_)
  ring

theorem exists_crossoverRankOneRegularSiteEdge_norm_sub_flat_le :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, ‖a‖^2≤1 →
      ∀ (b y : Fin (l+1) → ℝ) (R : Fin (l+1) → ℂ) {ρ : ℝ}, 0≤ρ → ρ≤1/48 →
      (∀ i, |b i|≤ρ ∧ |y i|≤ρ ∧ ‖R i-((1-‖a‖^2:ℝ):ℂ)‖≤ρ) →
      ‖crossoverRankOneRegularSiteEdge b y R a-ginibreFlatAugmentedSiteEdge (l+1) a‖≤C*ρ := by
  obtain ⟨C,hC,H⟩ := exists_crossoverLocalGaugedAugmented_sup_error (k:=1) (by decide)
  refine ⟨3*C,by positivity,?_⟩
  intro l hl a ha b y R ρ hρ hρ' hBound
  let g (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
  let h (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let V (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y i:ℂ)))
  let r (i : Fin (l+1)) := crossoverRankOneScalarMatrix (R i)
  have h1 : ρ≤1 := hρ'.trans (by norm_num)
  have hOne : (1:M) = crossoverRankOneScalarMatrix 1 := (one_smul ℂ (1:M)).symm
  have hx (x : ℝ) (hx : |x|≤ρ) : ‖((Real.exp (x/2):ℂ)-1)‖≤3*ρ := by
    have hx' : ‖((x/2:ℝ):ℂ)‖≤ρ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith
    rw [Complex.ofReal_exp]
    exact norm_crossoverRankOneRegular_exp_sub_one_le h1 hx'
  have hSize (i : Fin (l+1)) :
      ‖g i-1‖≤3*ρ ∧ ‖h i-1‖≤3*ρ ∧
        ‖r i-((1-‖a‖^2:ℝ):ℂ) • 1‖≤3*ρ ∧ ‖V i-1‖≤3*ρ := by
    refine ⟨?_,?_,?_,?_⟩
    · simp only [g,hOne,crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix]
      exact hx _ (by simpa only [abs_neg] using (hBound ((finRotate (l+1)).symm i)).1)
    · simp only [h,hOne,crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix]
      exact hx _ (hBound i).1
    · change ‖crossoverRankOneScalarMatrix (R i)-crossoverRankOneScalarMatrix ((1-‖a‖^2:ℝ):ℂ)‖≤_
      rw [crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix]
      exact (hBound i).2.2.trans (by linarith only [hρ])
    · simp only [V,hOne,crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix]
      apply norm_crossoverRankOneRegular_exp_sub_one_le h1
      simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using (hBound i).2.1
  have hPerturb := H l hl a ha g h r V (by positivity : 0≤3*ρ) (by linarith only [hρ']) hSize
  let e := crossoverRankOneSiteEdgeEquiv l
  have hEq : crossoverRankOneLocalGauged b y R a=crossoverLocalGaugedAugmented g h r V a := rfl
  rw [← crossoverRankOneSiteEdgeEquiv_flat l a]
  change ‖(crossoverRankOneLocalGauged b y R a).submatrix e e -
    (ginibreRingGaugedAugmentedFlat l 1 a).submatrix e e‖≤_
  rw [hEq]
  change ‖(crossoverLocalGaugedAugmented g h r V a-ginibreRingGaugedAugmentedFlat l 1 a).submatrix e e‖≤_
  rw [ginibreL2OperatorNorm_submatrix_equiv]
  exact hPerturb.trans_eq (by ring)

theorem exists_crossoverRankOneRegularSiteEdge_inverse {δ : ℝ} (hδ : 0<δ) :
    ∃ C K ε : ℝ, 0<C ∧ 1≤K ∧ 0<ε ∧ ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (R : Fin (l+1) → ℂ) {ρ : ℝ}, 0≤ρ → ρ≤ε →
      (∀ i, |b i|≤ρ ∧ |y i|≤ρ ∧ ‖R i-((1-‖a‖^2:ℝ):ℂ)‖≤ρ) →
      let D := crossoverRankOneRegularSiteEdge b y R a
      ‖D-ginibreFlatAugmentedSiteEdge (l+1) a‖≤C*ρ ∧ IsUnit D.det ∧ ‖D⁻¹‖≤K := by
  obtain ⟨C,hC,H⟩ := exists_crossoverRankOneRegularSiteEdge_norm_sub_flat_le
  let K₀ := 1+(2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  let ε := min (1/48) ((2*K₀*C)⁻¹)
  have hK : 1≤K₀ := le_add_of_nonneg_right (by positivity)
  have hK' : 0<K₀ := zero_lt_one.trans_le hK
  refine ⟨C,2*K₀,ε,hC,by linarith,by unfold ε; positivity,?_⟩
  intro l hl a ha b y R ρ hρ hρ' hSize D
  let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
  have hA : ‖a‖^2≤1 := by linarith
  have hN : ‖D-D₀‖≤C*ρ := H l hl a hA b y R hρ (hρ'.trans (min_le_left _ _)) hSize
  obtain ⟨hUnit,hInv⟩ := isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha
  have hIK : ‖D₀⁻¹‖≤K₀ := hInv.trans (by unfold K₀; linarith)
  have hSmall : ‖D₀⁻¹‖*‖D-D₀‖≤1/2 := by
    have hρ'' : ρ≤(2*K₀*C)⁻¹ := hρ'.trans (min_le_right _ _)
    calc
      _ ≤ K₀*(C*ρ) := mul_le_mul hIK hN (norm_nonneg _) hK'.le
      _ ≤ K₀*(C*(2*K₀*C)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ'' hC.le) hK'.le
      _ = _ := by field_simp [hK'.ne',hC.ne']
  obtain ⟨hDet,hD⟩ := isUnit_det_ginibrePerturbed_and_inverse_le D₀ D hUnit (by norm_num) hSmall
  norm_num at hD
  exact ⟨hN,hDet,hD.trans (mul_le_mul_of_nonneg_left hIK (by norm_num : 0≤(2:ℝ)))⟩

end NHBandPoisson
