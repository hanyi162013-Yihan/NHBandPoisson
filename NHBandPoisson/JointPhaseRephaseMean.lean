module

public import NHBandPoisson.JointPhaseRephaseNoise

/-! Rotation of the three nonamplitude mean sectors. The mixed
amplitude-output columns acquire the input phase in their block. -/

@[expose] public section

open scoped Matrix NNReal ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem pathPhaseEntryAction_add (k : PathPhaseEntryMultiplier W n) (A B : PathPhaseMatrix W n) :
    pathPhaseEntryAction k (A+B)=pathPhaseEntryAction k A+pathPhaseEntryAction k B := by
  ext p q
  simp only [pathPhaseEntryAction,Matrix.of_apply,Matrix.add_apply,add_mul]

theorem pathPhaseEntryAction_sub (k : PathPhaseEntryMultiplier W n) (A B : PathPhaseMatrix W n) :
    pathPhaseEntryAction k (A-B)=pathPhaseEntryAction k A-pathPhaseEntryAction k B := by
  ext p q
  simp only [pathPhaseEntryAction,Matrix.of_apply,Matrix.sub_apply,sub_mul]

theorem pathPhaseEntryAction_smul (k : PathPhaseEntryMultiplier W n) (c : ℂ) (A : PathPhaseMatrix W n) :
    pathPhaseEntryAction k (c • A)=c • pathPhaseEntryAction k A := by
  ext p q
  simp only [pathPhaseEntryAction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem pathPhaseEntryAction_sum {ι : Type*} (k : PathPhaseEntryMultiplier W n)
    (s : Finset ι) (A : ι → PathPhaseMatrix W n) :
    pathPhaseEntryAction k (∑ i∈s, A i)=∑ i∈s, pathPhaseEntryAction k (A i) := by
  ext p q
  simp only [pathPhaseEntryAction,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]

theorem pathPhaseEntryAction_eq_smul (k : PathPhaseEntryMultiplier W n)
    (A : PathPhaseMatrix W n) (c : ℂ) (h : ∀ p q, A p q≠0 → k p q=c) :
    pathPhaseEntryAction k A=c • A := by
  ext p q
  simp only [pathPhaseEntryAction,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hA : A p q=0
  · simp [hA]
  · rw [h p q hA,mul_comm]

theorem pathPhaseVertexColumn_ne_zero (u : Fin (n+1) → ℝ) (j : Fin (n+1)) (p q : PathPhaseSite W n)
    (h : pathPhaseVertexColumn W u j p q≠0) :
    p.2=0 ∧ q=(j,1) := by
  by_cases hp : p.2=0
  · refine ⟨hp,?_⟩
    by_contra hq
    exact h (by simp [pathPhaseVertexColumn,pathPhaseSpecialVector,Matrix.vecMulVec_apply,hq])
  · exact False.elim (h (by simp [pathPhaseVertexColumn,pathPhaseProjectedCornerVector,
      pathPhaseLiftVector,Matrix.vecMulVec_apply,hp]))

theorem pathPhaseVertexRow_ne_zero (t : Fin (n+1) → ℝ) (j : Fin (n+1)) (p q : PathPhaseSite W n)
    (h : pathPhaseVertexRow W t j p q≠0) :
    p=(j,1) ∧ q.2=0 := by
  by_cases hq : q.2=0
  · refine ⟨?_,hq⟩
    by_contra hp
    exact h (by simp [pathPhaseVertexRow,pathPhaseSpecialVector,Matrix.vecMulVec_apply,hp])
  · exact False.elim (h (by simp [pathPhaseVertexRow,pathPhaseProjectedCornerVector,
      pathPhaseLiftVector,Matrix.vecMulVec_apply,hq]))

theorem pathPhaseVertexDiagonal_ne_zero (j : Fin (n+1)) (p q : PathPhaseSite W n)
    (h : pathPhaseVertexDiagonal W j p q≠0) :
    p=(j,1) ∧ q=(j,1) := by
  constructor
  · by_contra hp
    exact h (by simp [pathPhaseVertexDiagonal,pathPhaseSpecialVector,Matrix.vecMulVec_apply,hp])
  · by_contra hq
    exact h (by simp [pathPhaseVertexDiagonal,pathPhaseSpecialVector,Matrix.vecMulVec_apply,hq])

theorem pathPhaseEntryAction_vertexMean_rotation (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1)
    (u t : Fin (n+1) → ℝ) (j : Fin (n+1)) (w : ℂ) (r : ℝ) :
    pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseVertexMean W u t j (ε j*w) r)=
      pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseVertexMean W u t j w r) := by
  have hN : ‖ε j‖=1 := congrArg NNReal.toReal (hε j)
  have hUnit : conj (ε j)*ε j=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hN,one_pow,Complex.ofReal_one]
  have hCZ : (1 : Fin (W+2))≠0 := by intro h; have := congrArg Fin.val h; simp_all
  have hBoth₁ : pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseVertexColumn W u j)=
      ε j • pathPhaseVertexColumn W u j := by
    apply pathPhaseEntryAction_eq_smul
    intro p q h
    obtain ⟨hp,rfl⟩ := pathPhaseVertexColumn_ne_zero u j p q h
    simp [pathPhaseTwoSidedRotation,pathPhaseOutputRotation,pathPhaseInputRotation,hp,hCZ]
  have hMix₁ : pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseVertexColumn W u j)=
      ε j • pathPhaseVertexColumn W u j := by
    apply pathPhaseEntryAction_eq_smul
    intro p q h
    obtain ⟨hp,rfl⟩ := pathPhaseVertexColumn_ne_zero u j p q h
    simp [pathPhaseMixedColumnRotation,hp,hCZ]
  have hBoth₂ : pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseVertexRow W t j)=
      (1:ℂ) • pathPhaseVertexRow W t j := by
    apply pathPhaseEntryAction_eq_smul
    intro p q h
    obtain ⟨rfl,hq⟩ := pathPhaseVertexRow_ne_zero t j p q h
    simp [pathPhaseTwoSidedRotation,pathPhaseOutputRotation,pathPhaseInputRotation,hq]
  have hMix₂ : pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseVertexRow W t j)=
      (1:ℂ) • pathPhaseVertexRow W t j := by
    apply pathPhaseEntryAction_eq_smul
    intro p q h
    obtain ⟨rfl,hq⟩ := pathPhaseVertexRow_ne_zero t j p q h
    simp [pathPhaseMixedColumnRotation,hq,hCZ]
  have hBoth₃ : pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseVertexDiagonal W j)=
      ε j • pathPhaseVertexDiagonal W j := by
    apply pathPhaseEntryAction_eq_smul
    intro p q h
    obtain ⟨rfl,rfl⟩ := pathPhaseVertexDiagonal_ne_zero j p q h
    simp [pathPhaseTwoSidedRotation,pathPhaseOutputRotation,pathPhaseInputRotation,hCZ]
  have hMix₃ : pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseVertexDiagonal W j)=
      (1:ℂ) • pathPhaseVertexDiagonal W j := by
    apply pathPhaseEntryAction_eq_smul
    intro p q h
    obtain ⟨rfl,rfl⟩ := pathPhaseVertexDiagonal_ne_zero j p q h
    simp [pathPhaseMixedColumnRotation,hCZ]
  simp only [pathPhaseVertexMean,pathPhaseEntryAction_add,pathPhaseEntryAction_sub,pathPhaseEntryAction_smul,
    hBoth₁,hBoth₂,hBoth₃,hMix₁,hMix₂,hMix₃,one_smul,smul_smul,map_mul]
  rw [show conj (ε j)*conj w*ε j=conj w by rw [mul_right_comm,hUnit,one_mul]]

theorem pathPhaseEntryAction_fixedMean_rotation (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseFixedMean W n)=
      pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseFixedMean W n) := by
  ext p q
  by_cases h : p=q
  · subst q
    by_cases hp : 2≤p.2.val
    · have h0 : p.2≠0 := by
        intro he
        simp [he] at hp
      have hN : ‖ε p.1‖=1 := congrArg NNReal.toReal (hε p.1)
      have hU : conj (ε p.1)*ε p.1=1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hN,one_pow,Complex.ofReal_one]
      simp [pathPhaseEntryAction,pathPhaseFixedMean,pathPhaseTwoSidedRotation,pathPhaseOutputRotation,
        pathPhaseInputRotation,pathPhaseMixedColumnRotation,hp,h0,hU]
    · simp [pathPhaseEntryAction,pathPhaseFixedMean,hp]
  · simp [pathPhaseEntryAction,pathPhaseFixedMean,Matrix.diagonal_apply_ne _ h]

theorem pathPhaseEntryAction_transverseMean_rotation (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1)
    (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) :
    pathPhaseEntryAction (pathPhaseTwoSidedRotation ε) (pathPhaseTransverseMean W u t (fun j ↦ ε j*w j))=
      pathPhaseEntryAction (pathPhaseMixedColumnRotation ε) (pathPhaseTransverseMean W u t w) := by
  have hN (j : Fin (n+1)) : ‖ε j‖=1 := congrArg NNReal.toReal (hε j)
  simp only [pathPhaseTransverseMean,pathPhaseEntryAction_add,pathPhaseEntryAction_sum,
    pathPhaseEntryAction_fixedMean_rotation ε hε,norm_mul,hN,one_mul,
    pathPhaseEntryAction_vertexMean_rotation ε hε]

end NHBandPoisson
