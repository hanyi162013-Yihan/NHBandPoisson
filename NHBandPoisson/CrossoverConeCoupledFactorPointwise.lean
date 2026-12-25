module

public import NHBandPoisson.CrossoverConeFactorNearIdentity
public import NHBandPoisson.CrossoverConeGramFactorComparison
public import NHBandPoisson.CrossoverConeIsotropicFactorTailBound

/-! The paired factor error is bounded by the paired Gram error and a
fourth-order Gaussian tail. -/

public noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

set_option maxHeartbeats 3100000 in
theorem exists_sq_norm_crossoverConeCoupledEulerFactorReadout_le_gram (k : ℕ) :
    ∃ r > 0, ∃ ρ > 0, ∃ C ≥ 0, ∀ {t : ℝ} (ht : 0 < t), t ≤ min 1 (ρ^2) →
      ∀ q : E[k+1] × E[k+1],
      let p := crossoverConeCoupledEulerFactorReadout k r ht q
      let a := crossoverConeGramReadout p.1
      let b := crossoverConeGramReadout p.2
      let tail := C*t^2*‖q.2‖^4
      (‖p.1-1‖^2 ≤ 4*‖a-1‖^2) ∧
      (‖p.2-1‖^2 ≤ 4*‖b-1‖^2+tail) ∧
      ‖p.1-p.2‖^2 ≤ 4*‖a-b‖^2+tail := by
  obtain ⟨r,hr,hA⟩ := exists_norm_crossoverConeClippedEulerFactorReadout_near_identity k
  obtain ⟨ρ,hρ,hB⟩ := exists_norm_crossoverConeIsotropicEulerFactorReadout_near_identity k
  let D : ℝ := 6*‖(1:M[k+1])‖^2+(((k+1:ℕ):ℝ)^2)/2
  have hD : 0 ≤ D := by unfold D; positivity
  let C : ℝ := (2*((1/4:ℝ)^2+D))/ρ^4+2/ρ^2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨r,hr,ρ,hρ,C,hC,?_⟩
  intro t ht ht₁ q p a b tail
  let A := p.1
  let B := p.2
  have hA' : ‖A-1‖ ≤ 1/4 := hA (Real.sqrt t • q.1)
  have hAL : A.IsLowerTriangular :=
    crossoverConeClippedEulerFactorReadout_lower k r (Real.sqrt t • q.1)
  have hAD (i : Fin (k+1)) : star (A i i)=A i i :=
    crossoverConeClippedEulerFactorReadout_realDiag k r (Real.sqrt t • q.1) i
  have hBL : B.IsLowerTriangular := (crossoverConeIsotropicEulerFactorReadout_lower_and_realDiag k ht q.2).1
  have hBD (i : Fin (k+1)) : star (B i i)=B i i :=
    (crossoverConeIsotropicEulerFactorReadout_lower_and_realDiag k ht q.2).2 i
  have hIL : (1:M[k+1]).IsLowerTriangular := Matrix.blockTriangular_one
  have hID (i : Fin (k+1)) : star ((1:M[k+1]) i i)=(1:M[k+1]) i i := by
    simp only [Matrix.one_apply_eq,star_one]
  have hAmean : ‖A-1‖^2 ≤ 4*‖a-1‖^2 := by
    have hNear : ‖A-1‖+‖(1:M[k+1])-1‖ ≤ (1:ℝ)/2 := by
      simp only [sub_self,norm_zero,add_zero]
      linarith only [hA']
    have h := frobenius_norm_crossoverConeLowerFactor_sub_le_two_gram A 1 hAL hIL hAD hID hNear
    simp only [Matrix.conjTranspose_one,Matrix.mul_one] at h
    change ‖A-1‖ ≤ 2*‖a-1‖ at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  refine ⟨hAmean,?_⟩
  have hTail₀ : 0 ≤ tail := by unfold tail; positivity
  by_cases hcore : Real.sqrt t*‖q.2‖ ≤ ρ
  · have hB' : ‖B-1‖ ≤ 1/4 := hB ht (le_trans ht₁ (min_le_right _ _)) q.2 hcore
    have hBB : ‖B-1‖ + ‖(1:M[k+1])-1‖ ≤ (1:ℝ)/2 := by
      simp only [sub_self,norm_zero,add_zero]
      linarith only [hB']
    have hAB : ‖A-1‖ + ‖B-1‖ ≤ (1:ℝ)/2 := by linarith only [hA',hB']
    have hBmean := frobenius_norm_crossoverConeLowerFactor_sub_le_two_gram B 1 hBL hIL hBD hID hBB
    simp only [Matrix.conjTranspose_one,Matrix.mul_one] at hBmean
    change ‖B-1‖ ≤ 2*‖b-1‖ at hBmean
    have hDiff := frobenius_norm_crossoverConeLowerFactor_sub_le_two_gram A B hAL hBL hAD hBD hAB
    change ‖A-B‖ ≤ 2*‖a-b‖ at hDiff
    exact ⟨((pow_le_pow_left₀ (norm_nonneg _) hBmean 2).trans_eq (by ring)).trans (le_add_of_nonneg_right hTail₀),
      ((pow_le_pow_left₀ (norm_nonneg _) hDiff 2).trans_eq (by ring)).trans (le_add_of_nonneg_right hTail₀)⟩
  · have hρSq := pow_le_pow_left₀ hρ.le (le_of_not_ge hcore) 2
    rw [mul_pow,Real.sq_sqrt ht.le] at hρSq
    have hρFourth := pow_le_pow_left₀ (sq_nonneg ρ) hρSq 2
    rw [show (ρ^2)^2 = ρ^4 by ring,mul_pow,show (‖q.2‖^2)^2 = ‖q.2‖^4 by ring] at hρFourth
    have hConst : 1 ≤ (t^2*‖q.2‖^4)/ρ^4 := (le_div_iff₀ (pow_pos hρ _)).mpr (by simpa only [one_mul] using hρFourth)
    have hQuad : t*‖q.2‖^2 ≤ (t^2*‖q.2‖^4)/ρ^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hρ),show t^2*‖q.2‖^4=(t*‖q.2‖^2)^2 by ring]
      exact (mul_le_mul_of_nonneg_left hρSq
        (show 0 ≤ t*‖q.2‖^2 by positivity)).trans_eq (by ring)
    have hBnd : ‖B-1‖^2 ≤ D+t*‖q.2‖^2 :=
      frobenius_norm_sub_one_sq_crossoverConeIsotropicEulerFactorReadout_le k ht (le_trans ht₁ (min_le_left _ _)) q.2
    have hA₄ := pow_le_pow_left₀ (norm_nonneg _) hA' 2
    have hSum : 2*(‖A-1‖^2+‖B-1‖^2) ≤ tail := by
      calc
        _ ≤ 2*((1/4:ℝ)^2+D)+2*(t*‖q.2‖^2) := by linarith only [hA₄,hBnd]
        _ ≤ (2*((1/4:ℝ)^2+D))*((t^2*‖q.2‖^4)/ρ^4) + 2*((t^2*‖q.2‖^4)/ρ^2) :=
          add_le_add (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hConst (by positivity : 0 ≤ 2*((1/4:ℝ)^2+D)))
            (mul_le_mul_of_nonneg_left hQuad (by norm_num))
        _ = _ := by unfold tail C; ring
    have hD' : ‖A-B‖^2 ≤ 2*(‖A-1‖^2+‖B-1‖^2) := by
      have hV : A-B=(A-1)-(B-1) := by abel
      rw [hV]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith only [sq_nonneg (‖A-1‖-‖B-1‖)])
    have hBtail : ‖B-1‖^2 ≤ tail := by linarith only [hSum,sq_nonneg ‖A-1‖,sq_nonneg ‖B-1‖]
    exact ⟨hBtail.trans (le_add_of_nonneg_left (by positivity)),
      hD'.trans (hSum.trans (le_add_of_nonneg_left (by positivity)))⟩

end NHBandPoisson
