module

public import NHBandPoisson.CrossoverArcAmplitudeMean

/-! The difference of spatial pin and companion sources sends the input
normal into the weighted output normal. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => Fin 1
local notation "I" => J×K
local notation "P" => Fin l

theorem crossoverArcAmplitudeMeanKernel_mulVec (q : J→ℂ) (hq : ∀ i,q i≠0) :
    crossoverArcAmplitudeMeanKernel q *ᵥ q=q := by
  funext i
  let m := crossoverArcAmplitudeNeighborMass q i
  have hm : 0<m := (sq_pos_of_pos (norm_pos_iff.mpr (hq i))).trans_le
    (sq_norm_le_crossoverArcAmplitudeNeighborMass q i)
  have h (j : J) : crossoverArcAmplitudeMeanKernel q i j*q j=
      (q i/(m:ℂ))*(if Adjacent i j then (‖q j‖^2:ℝ) else 0:ℝ) := by
    by_cases hj : Adjacent i j
    · simp only [crossoverArcAmplitudeMeanKernel,Matrix.of_apply,ite_eq_left hj]
      calc
        _ = (q i/(m:ℂ))*(q j*conj (q j)) := by ring
        _ = _ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    · simp [crossoverArcAmplitudeMeanKernel,hj]
  change (∑ j,crossoverArcAmplitudeMeanKernel q i j*q j)=q i
  simp only [h,← Finset.mul_sum,← Complex.ofReal_sum]
  change (q i/(m:ℂ))*(m:ℂ)=q i
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')

theorem crossoverArcAmplitudeMeanKernel_reindex_mul (Q : Matrix I K ℂ)
    (hq : ∀ i,Q (i,0) 0≠0) :
    let A := crossoverArcAmplitudeMeanKernel (fun i ↦ Q (i,0) 0)
    A.submatrix (fun i : I ↦ i.1) (fun i : I ↦ i.1)*Q=Q := by
  intro A
  ext ⟨i,x⟩ j
  have hx : x=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst x j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one,Matrix.submatrix_apply]
  exact congrFun (crossoverArcAmplitudeMeanKernel_mulVec (fun i ↦ Q (i,0) 0) hq) i

def crossoverArcAmbientRankOneSource (Q : Matrix I K ℂ) (a z : J→ℂ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i : I ↦ z i.1)-∑ i : J,
    ginibreRingAmplitudeBlock (k:=1) i*(Q*crossoverRankOneScalarMatrix (a i))*
      ((flagConstraintCovariance (ginibreRingAmplitudeActive i) Q)⁻¹*Qᴴ*ginibreRingAmplitudeActive (k:=1) i)

theorem crossoverArcAmbientRankOneSource_mul_normal (Q : Matrix I K ℂ)
    (hq : ∀ i,Q (i,0) 0≠0) (a z : J→ℂ) :
    crossoverArcAmbientRankOneSource Q a z*Q=Matrix.diagonal (fun i : I ↦ z i.1-a i.1)*Q := by
  unfold crossoverArcAmbientRankOneSource
  rw [ginibreRingAmplitudeMean_eq_rankOneKernel Q hq a,Matrix.sub_mul,Matrix.mul_assoc,
    crossoverArcAmplitudeMeanKernel_reindex_mul Q hq,← Matrix.sub_mul,Matrix.diagonal_sub]

theorem crossoverArcAmbientRankOneSource_annihilates_compressed_normal
    (Q Q₀ : Matrix I K ℂ) (L : Matrix I P ℂ) (a g : J→ℂ) (w r : ℂ)
    (hq : ∀ i,Q (i,0) 0≠0)
    (hL : (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1)
    (hWeighted : r • Q₀=Matrix.diagonal (fun i : I ↦ g i.1)*Q) :
    Lᴴ*crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+w*g i)*Q=0 := by
  have hO : Lᴴ*Q₀=0 := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at hL
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₁] using congrArg Matrix.toBlocks₂₁ hL
  have hS : crossoverArcAmbientRankOneSource Q a (fun i ↦ a i+w*g i)*Q=
      (w*r) • Q₀ := by
    rw [crossoverArcAmbientRankOneSource_mul_normal Q hq]
    simp only [add_sub_cancel_left]
    change Matrix.diagonal (w • (fun i : I ↦ g i.1))*Q=_
    rw [Matrix.diagonal_smul,Matrix.smul_mul,← hWeighted,smul_smul]
  rw [Matrix.mul_assoc,hS,Matrix.mul_smul,hO,smul_zero]

end NHBandPoisson
