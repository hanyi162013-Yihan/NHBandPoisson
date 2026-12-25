module

public import NHBandPoisson.CrossoverArcIdealPhysicalEuler
public import NHBandPoisson.CrossoverArcCanonicalSourceBound

/-! For the physical ideal matrix, the backward cut is equivalent to
the forward cut plus a microscopic diagonal correction. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "S" => Matrix (J⊕J) (J⊕J) ℂ
local notation "N" => Unit⊕Unit
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverArcIdealBackwardPhysicalShift (b y : J→ℝ) (g : J→ℂ) (t : ℂ) : S :=
  let Z := crossoverArcPhysicalCausalTop b (fun i ↦ t*g i)
  Matrix.fromBlocks (0:M) Z ((3/2:ℝ) • crossoverArcGaugedSourceLower y Z) 0

def crossoverArcIdealPhysicalCutCorrection (g : J→ℂ) (t : ℂ) : S :=
  Matrix.fromBlocks (0:M) 0 (Matrix.diagonal (fun i ↦ (3/2:ℂ)*conj (t*g i))) 0

set_option maxHeartbeats 5600000 in
theorem det_crossoverArcIdealBackwardPhysicalBorder_eq_corrected (b y : J→ℝ) (g : J→ℂ) (t : ℂ) :
    let F := crossoverArcIdealForwardPhysicalBorder b y g t
    (Matrix.fromBlocks (1+crossoverArcIdealBackwardPhysicalShift b y g t) F.toBlocks₁₂ F.toBlocks₂₁
      (0:Matrix N N ℂ)).det=
    (Matrix.fromBlocks (F.toBlocks₁₁+crossoverArcIdealPhysicalCutCorrection g t)
      F.toBlocks₁₂ F.toBlocks₂₁ (0:Matrix N N ℂ)).det := by
  intro B₀
  let F := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let h (i : J) := (Real.sqrt (F i):ℂ)
  let v (i : J) := crossoverArcPhysicalCausalReciprocal b y i
  let f (i : J) := conj (g i)*h i*conj (u i)
  let c := (3/2:ℂ)*conj t
  let α := ((∑ i : J,(F i)⁻¹):ℝ)
  let κ := (3/2:ℂ)*((Real.sqrt α:ℂ)⁻¹)
  let v₀ (i : J) := (3/2:ℂ)*(u i*(crossoverRankOneReciprocalNormal F i:ℂ))
  let f₀ (i : J) := (c/κ)*f i
  let p (i : J) := g i*(crossoverRankOnePositiveNormal F i:ℂ)
  let Z := crossoverArcPhysicalCausalTop b (fun i ↦ t*g i)
  let A := Matrix.fromBlocks (1:M) Z 0 (1:M)
  have hF (i : J) : 0<F i := crossoverRankOnePhysicalMass_pos b i
  have hα : 0<α := Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hF i)) Finset.univ_nonempty
  have hκ : κ≠0 := mul_ne_zero (by norm_num) (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'))
  have hh (i : J) : h i≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hF i)).ne'
  have hv (i : J) : v₀ i=κ*v i := by
    unfold v₀ v κ crossoverArcPhysicalCausalReciprocal crossoverRankOneReciprocalNormal
    change (3/2:ℂ)*(u i*(Real.sqrt ((F i)⁻¹/α):ℂ))=
      (3/2:ℂ)*(Real.sqrt α:ℂ)⁻¹*(u i/(Real.sqrt (F i):ℂ))
    rw [Real.sqrt_div (inv_nonneg.mpr (hF i).le),Real.sqrt_inv,Complex.ofReal_div,Complex.ofReal_inv]
    ring
  have hOuter : crossoverArcCausalOuter v₀ f₀=c • crossoverArcCausalOuter v f := by
    ext i j
    simp only [crossoverArcCausalOuter,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,hv,f₀]
    field_simp [hκ]
  have hForward : crossoverArcForwardCausalOuter v₀ f₀=c • crossoverArcForwardCausalOuter v f := by
    ext i j
    simp only [crossoverArcForwardCausalOuter,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,hv,f₀]
    field_simp [hκ]
  have hDiagonal (i : J) : v₀ i*f₀ i=(3/2:ℂ)*conj (t*g i) := by
    rw [hv]
    change (κ*(u i/h i))*((c/κ)*(conj (g i)*h i*conj (u i)))=_
    have hU : u i*conj (u i)=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_crossoverRankOneAngularScalar,one_pow,Complex.ofReal_one]
    calc
      _=c*conj (g i)*(u i*conj (u i)) := by field_simp [hκ,hh i]
      _=_ := by rw [hU,mul_one]; simp [c,mul_assoc]
  have hTop : Z=t • crossoverArcForwardCausalOuter (fun i ↦ g i*h i) (fun i ↦ (h i)⁻¹) := by
    ext i j
    by_cases hij : j < i <;> simp [Z,crossoverArcPhysicalCausalTop,crossoverArcAmplitudeStaircase,
      crossoverArcForwardCausalOuter,crossoverStaircaseMinor,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.smul_apply,smul_eq_mul,hij,div_eq_mul_inv,h] <;> ring
  have hLow : (3/2:ℝ) • crossoverArcGaugedSourceLower y Z=-crossoverArcCausalOuter v₀ f₀ := by
    change (3/2:ℝ) • (Matrix.diagonal u*(-Zᴴ)*Matrix.diagonal (conj ∘ u))=_
    rw [crossoverArcPhysicalCausal_lower_eq_outer,hOuter]
    ext i j
    simp only [crossoverArcCausalOuter,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,
      Complex.real_smul,Matrix.neg_apply,smul_eq_mul,crossoverArcPhysicalCausalColumn,v,f]
    simp [c,u,h,mul_assoc]
    ring
  have hBackward : 1+crossoverArcIdealBackwardPhysicalShift b y g t=
      A+Matrix.fromBlocks (0:M) 0 (-crossoverArcCausalOuter v₀ f₀) 0 := by
    unfold crossoverArcIdealBackwardPhysicalShift
    rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_add,Matrix.fromBlocks_add]
    simp only [zero_add,add_zero]
    change Matrix.fromBlocks (1:M) Z ((3/2:ℝ) • crossoverArcGaugedSourceLower y Z) 1=_
    rw [hLow]
  have hForward' : B₀.toBlocks₁₁+crossoverArcIdealPhysicalCutCorrection g t=
      A+Matrix.fromBlocks (0:M) 0 (crossoverArcForwardCausalOuter v₀ f₀+
        Matrix.diagonal (fun i ↦ v₀ i*f₀ i)) 0 := by
    unfold B₀ crossoverArcIdealForwardPhysicalBorder crossoverArcIdealPhysicalCutCorrection
    simp only [Matrix.toBlocks_fromBlocks₁₁,hForward,hDiagonal,A,Matrix.fromBlocks_add,zero_add,add_zero,hTop]
    rfl
  rw [hBackward,hForward']
  change (Matrix.fromBlocks _ (crossoverPairedNormalColumns p v₀) _ (0:Matrix N N ℂ)).det=_
  exact det_crossoverArcWeightedBorder_reverse_lowerCut A p v₀ f₀ B₀.toBlocks₂₁

theorem ginibreComplexFrobeniusSq_crossoverArcIdealPhysicalCutCorrection_le
    (g : J→ℂ) (hG : ∀ i,‖g i‖≤1) (t : ℂ) :
    HS (crossoverArcIdealPhysicalCutCorrection g t)≤(9/4:ℝ)*(l+1:ℝ)*‖t‖^2 := by
  let v : J→ℂ := fun _ ↦ 3/2
  let f (i : J) := conj (t*g i)
  have h (i : J) : ‖f i‖≤‖t‖ := by
    unfold f
    rw [Complex.norm_conj,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hG i)
  have hNorm := ginibreComplexFrobeniusSq_crossoverArcCutReversalDiagonal_le v f (V:=3/2)
    (fun i ↦ by unfold v; norm_num [norm_div]) h
  have hEq : HS (crossoverArcIdealPhysicalCutCorrection g t)=HS (Matrix.diagonal (fun i ↦ v i*f i)) := by
    simp only [crossoverArcIdealPhysicalCutCorrection,ginibreComplexFrobeniusSq,Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero,zero_add,v,f]
  rw [hEq]
  exact hNorm.trans_eq (by ring)

end NHBandPoisson
