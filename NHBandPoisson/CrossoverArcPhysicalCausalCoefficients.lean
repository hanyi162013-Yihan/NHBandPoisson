module

public import NHBandPoisson.CrossoverArcCausalOuterResponse
public import NHBandPoisson.CrossoverArcPhysicalStaircaseModeResidual
public import NHBandPoisson.CrossoverRankOneRegularSiteEdge

/-! The actual idealized arc source is a causal staircase whose lower
rows vary only with the local height and angle increments. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "N" => Matrix (J⊕J) (Unit⊕Unit) ℂ
local notation "Rotate" => finRotate (l+1)

def crossoverArcPhysicalCausalTop (b : J→ℝ) (s : J→ℂ) : M :=
  Matrix.diagonal s*crossoverArcAmplitudeStaircase
    (fun i ↦ (Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ))

def crossoverArcPhysicalCausalReciprocal (b y : J→ℝ) (i : J) : ℂ :=
  crossoverRankOneAngularScalar y i/(Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)

def crossoverArcPhysicalCausalColumn (b y : J→ℝ) (s : J→ℂ) (j : J) : ℂ :=
  -conj (s j)*(Real.sqrt (crossoverRankOnePhysicalMass b j):ℂ)*conj (crossoverRankOneAngularScalar y j)

theorem crossoverArcPhysicalCausal_lower_eq_outer (b y : J→ℝ) (s : J→ℂ) :
    let u := crossoverRankOneAngularScalar y
    Matrix.diagonal u*(-(crossoverArcPhysicalCausalTop b s)ᴴ)*Matrix.diagonal (conj ∘ u)=
      crossoverArcCausalOuter (crossoverArcPhysicalCausalReciprocal b y) (crossoverArcPhysicalCausalColumn b y s) := by
  intro u
  ext i j
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply,Matrix.conjTranspose_apply,
    Function.comp_apply,crossoverArcPhysicalCausalTop,crossoverArcAmplitudeStaircase,Matrix.of_apply,
    crossoverArcCausalOuter,Matrix.transpose_apply,crossoverStaircaseMinor,id_eq]
  by_cases h : i < j <;> simp [h,crossoverArcPhysicalCausalReciprocal,crossoverArcPhysicalCausalColumn,
    Complex.star_def,map_div₀,u] <;> ring

theorem crossoverArcPhysicalCausalReciprocal_forward (b y : J→ℝ) (hb : (∑ i,b i)=0)
    (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ)) (i : J) :
    crossoverArcPhysicalCausalReciprocal b y (Rotate i)=crossoverArcPhysicalCausalReciprocal b y i*
      Complex.exp (-(b i:ℂ)/2+Complex.I*(y i:ℂ)) := by
  let f := crossoverRankOnePhysicalMass b
  have hF (j : J) : 0<f j := crossoverRankOnePhysicalMass_pos b j
  have hRatio := (div_eq_iff (hF i).ne').mp (crossoverRankOnePhysicalMass_ratio b hb i)
  change f (Rotate i)=Real.exp (b i)*f i at hRatio
  have hS : Real.sqrt (f (Rotate i))=Real.exp (b i/2)*Real.sqrt (f i) := by
    rw [hRatio,Real.sqrt_mul (Real.exp_nonneg _),← Real.exp_half]
  unfold crossoverArcPhysicalCausalReciprocal
  change crossoverRankOneAngularScalar y (Rotate i)/(Real.sqrt (f (Rotate i)):ℂ)=_
  have hNeg : -(b i:ℂ)/2=((-b i/2:ℝ):ℂ) := by push_cast; rfl
  rw [crossoverRankOneAngularScalar_forward y m hy i,hS,Complex.ofReal_mul,
    Complex.exp_add,hNeg,← Complex.ofReal_exp,show -b i/2=-(b i/2) by ring,
    Real.exp_neg,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos (b i/2)).ne']
  <;> ring

theorem norm_crossoverArcPhysicalCausalReciprocal_forward_sub_le (b y : J→ℝ) (hb : (∑ i,b i)=0)
    (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ)) {ρ : ℝ} (hρ : ρ≤1)
    (hSize : ∀ i,|b i|+|y i|≤ρ) (i : J) :
    ‖crossoverArcPhysicalCausalReciprocal b y i-crossoverArcPhysicalCausalReciprocal b y (Rotate i)‖≤
      (3*ρ)*‖crossoverArcPhysicalCausalReciprocal b y i‖ := by
  let t := -(b i:ℂ)/2+Complex.I*(y i:ℂ)
  have ht : ‖t‖≤ρ := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_div,norm_neg,Complex.norm_real,Complex.norm_ofNat,Real.norm_eq_abs,
      norm_mul,Complex.norm_I,one_mul]
    linarith only [hSize i,abs_nonneg (b i)]
  rw [norm_sub_rev,crossoverArcPhysicalCausalReciprocal_forward b y hb m hy,
    ← mul_sub_one,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_crossoverRankOneRegular_exp_sub_one_le hρ ht) (norm_nonneg _)

theorem ginibreComplexFrobeniusSq_crossoverArcPhysicalCausalLower_flatResponse_sub_le
    (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ)) (s : J→ℂ)
    {ρ V F : ℝ} (hρ₀ : 0≤ρ) (hρ : ρ≤1) (hSize : ∀ i,|b i|+|y i|≤ρ)
    (hV : ∀ i,‖crossoverArcPhysicalCausalReciprocal b y i‖≤V)
    (hF : ∀ i,‖crossoverArcPhysicalCausalColumn b y s i‖≤F) :
    let u := crossoverRankOneAngularScalar y
    let A := Matrix.diagonal u*(-(crossoverArcPhysicalCausalTop b s)ᴴ)*Matrix.diagonal (conj ∘ u)
    let K := ginibreFlatEdgeKernel (l+1)
    ginibreComplexFrobeniusSq (K⁻¹*A-(3/2:ℝ) • A)≤
      (2*‖K⁻¹‖^2/9)*((l+1:ℝ)^2*(3*ρ*V)^2*F^2+4*(l+1:ℝ)*V^2*F^2) := by
  intro u A K
  unfold A
  rw [crossoverArcPhysicalCausal_lower_eq_outer]
  exact ginibreComplexFrobeniusSq_crossoverArcCausalOuter_flatResponse_sub_le
    (crossoverArcPhysicalCausalReciprocal b y) (crossoverArcPhysicalCausalColumn b y s) hV hF
    (fun i ↦ (norm_crossoverArcPhysicalCausalReciprocal_forward_sub_le b y hb m hy hρ hSize i).trans
      (mul_le_mul_of_nonneg_left (hV i) (mul_nonneg (by norm_num) hρ₀)))

theorem norm_crossoverArcWeightedPhysicalNormalResidual_le
    (b y : J→ℝ) (hb : (∑ i,b i)=0) (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ)) (g : J→ℂ)
    {ρ : ℝ} (hρ₀ : 0≤ρ) (hρ : ρ≤1) (hSize : ∀ i,|b i|+|y i|≤ρ) :
    let F := crossoverRankOnePhysicalMass b
    let v := crossoverRankOnePositiveNormal F
    let z := crossoverRankOneReciprocalNormal F
    let u := crossoverRankOneAngularScalar y
    let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(z i:ℂ))
    ‖ginibreFlatAugmentedSiteEdge (l+1) 0*P-P*crossoverRankOneNormalEigenvalues 0‖≤3*ρ := by
  intro F v z u P
  let Q := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ u i*(z i:ℂ))
  have h := norm_crossoverRankOnePhysicalNormalResidual_le 0 (by simp) b y hb m hy hρ₀ hρ hSize
  change ‖ginibreFlatAugmentedSiteEdge (l+1) 0*Q-Q*crossoverRankOneNormalEigenvalues 0‖≤_ at h
  have hEq : ginibreFlatAugmentedSiteEdge (l+1) 0*P-P*crossoverRankOneNormalEigenvalues 0=
      ginibreFlatAugmentedSiteEdge (l+1) 0*Q-Q*crossoverRankOneNormalEigenvalues 0 := by
    have hBlock (a b : J→ℂ) :
        let R := crossoverPairedNormalColumns a b
        let D : Matrix J Unit ℂ := Matrix.of (fun i _ ↦ b i)
        ginibreFlatAugmentedSiteEdge (l+1) 0*R-R*crossoverRankOneNormalEigenvalues 0=
        Matrix.fromBlocks (0:Matrix J Unit ℂ) 0 0
          (ginibreFlatEdgeKernel (l+1)*D-(2/3:ℂ) • D) := by
      intro R D
      have hD : ginibreFlatAugmentedSiteEdge (l+1) 0=Matrix.fromBlocks (1:M) 0 0 (ginibreFlatEdgeKernel (l+1)) := by
        simp [ginibreFlatAugmentedSiteEdge]
      have hE : crossoverRankOneNormalEigenvalues 0=Matrix.fromBlocks (1:Matrix Unit Unit ℂ) 0 0
          ((2/3:ℂ) • (1:Matrix Unit Unit ℂ)) := by simp [crossoverRankOneNormalEigenvalues]
      rw [hD,hE]
      simp only [R,crossoverPairedNormalColumns,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
        Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,smul_zero,zero_add,add_zero]
      ext (i|i) (j|j) <;> simp [D]
    exact (hBlock (fun i ↦ g i*(v i:ℂ)) (fun i ↦ u i*(z i:ℂ))).trans
      (hBlock (fun i ↦ (v i:ℂ)) (fun i ↦ u i*(z i:ℂ))).symm
  rw [hEq]
  exact h

end NHBandPoisson
