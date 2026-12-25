module

public import NHBandPoisson.JointBlockRotationFrames
public import NHBandPoisson.JointPhaseAlignedProjection
public import NHBandPoisson.OpenJointScalarRotation

/-! The rotated spectral diagonal and its projected transverse mean. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ}

theorem jointAngleBlock_apply (w : ℂ) (i j : Fin (W+2)) :
    jointAngleBlock W w i j=
      if i=0 then
        if j=0 then w else if j=1 then (Real.sqrt (1-‖w‖^2):ℂ) else 0
      else if i=1 then
        if j=0 then (Real.sqrt (1-‖w‖^2):ℂ) else if j=1 then -conj w else 0
      else if i=j then 1 else 0 := by
  let e := jointAngleBlockIndex W
  have h0 : e (.inl 0)=0 := Fin.ext rfl
  have h1 : e (.inl 1)=1 := Fin.ext rfl
  have h01 : (0:Fin (W+2))≠1 := by intro h; have he := congrArg Fin.val h; simp at he
  have h0r (k : Fin W) : e (.inr k)≠0 := fun h ↦ Sum.inr_ne_inl (e.injective (h.trans h0.symm))
  have h1r (k : Fin W) : e (.inr k)≠1 := fun h ↦ Sum.inr_ne_inl (e.injective (h.trans h1.symm))
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  change (Matrix.fromBlocks (jointAngleCore w) 0 0 (1:Matrix (Fin W) (Fin W) ℂ))
    (e.symm (e a)) (e.symm (e b))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hf (a : Fin 2) : a=0 ∨ a=1 := by fin_cases a <;> decide
  rcases a with a | a <;> rcases b with b | b
  · rcases hf a with rfl | rfl <;> rcases hf b with rfl | rfl <;>
      simp [jointAngleCore,h0,h1,h01,Ne.symm h01]
  · rcases hf a with rfl | rfl <;> simp [h0,h1,h01,Ne.symm h01,h0r b,h1r b]
  · rcases hf b with rfl | rfl <;> simp [h0,h1,h0r a,h1r a]
  · rw [Matrix.fromBlocks_apply₂₂,Matrix.one_apply,ite_eq_right (h0r a),ite_eq_right (h1r a)]
    simp only [Equiv.apply_eq_iff_eq,Sum.inr.injEq]

noncomputable def pathPhaseAngleShift (W : ℕ) (w : Fin (n+1) → ℂ) : PathPhaseMatrix W n :=
  diagonalBlockMatrix (fun j ↦ jointAngleBlock W (w j))

theorem pathPhaseAngleShift_apply (w : Fin (n+1) → ℂ) (p q : PathPhaseSite W n) :
    pathPhaseAngleShift W w p q = if p.1=q.1 then jointAngleBlock W (w p.1) p.2 q.2 else 0 := rfl

theorem pathPhaseAngleShift_supported (w : Fin (n+1) → ℂ) (p q : PathPhaseSite W n)
    (h : ¬OpenAdjacent p.1 q.1) : pathPhaseAngleShift W w p q=0 := by
  rw [pathPhaseAngleShift_apply,ite_eq_right (fun h' ↦ h (Or.inl h'))]

theorem pathPhaseAngleShift_transpose (w : Fin (n+1) → ℂ) :
    (pathPhaseAngleShift W w)ᵀ=pathPhaseAngleShift W w := by
  ext p q
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  simp only [Matrix.transpose_apply,pathPhaseAngleShift_apply,Prod.fst,Prod.snd]
  by_cases h : i=j
  · subst j
    simp only [if_true,jointAngleBlock_apply]
    by_cases ha : a=0 <;> by_cases ha' : a=1 <;> by_cases hb : b=0 <;> by_cases hb' : b=1 <;>
      simp [ha,ha',hb,hb',eq_comm]
  · simp [h,Ne.symm h]

theorem pathPhaseAmplitudePart_angleShift (w : Fin (n+1) → ℂ) :
    pathPhaseAmplitudePart (pathPhaseAngleShift W w)=Matrix.diagonal w := by
  ext i j
  change pathPhaseAngleShift W w (i,0) (j,0)=_
  rw [pathPhaseAngleShift_apply,jointAngleBlock_apply]
  by_cases h : i=j <;> simp [h,Matrix.diagonal_apply]

theorem pathPhaseAngleShift_mixedColumn (w : Fin (n+1) → ℂ)
    (i : Fin (n+1)) (q : PathPhaseSite W n) (hq : q.2≠0) :
    pathPhaseAngleShift W w (i,0) q=
      ((Real.sqrt (1-‖w q.1‖^2):ℂ)*pathPhaseSpecialVector W q.1 q)*
        (Matrix.diagonal (Pi.single q.1 1) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i q.1 := by
  obtain ⟨j,b⟩ := q
  by_cases h : i=j
  · subst i
    by_cases hb : b=1 <;>
      simp [pathPhaseAngleShift_apply,jointAngleBlock_apply,hq,hb,pathPhaseSpecialVector]
  · simp [pathPhaseAngleShift_apply,h,pathPhaseSpecialVector]

theorem pathPhaseNoiseColumnCorrection_angleShift (u : Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℂ) (i : Fin (n+1)) (q : PathPhaseSite W n) (hq : q.2≠0)
    (hi : OpenAdjacent i q.1) :
    pathPhaseNoiseColumnCorrection u (pathPhaseAngleShift W w) (i,0) q=
      ((Real.sqrt (1-‖w q.1‖^2):ℂ)*pathPhaseSpecialVector W q.1 q)*
        pathAngleNormalMatrix u (Pi.single q.1 1) i q.1 := by
  let c := (Real.sqrt (1-‖w q.1‖^2):ℂ)*pathPhaseSpecialVector W q.1 q
  let J := Finset.univ.filter (fun j ↦ OpenAdjacent j q.1)
  have hTerm (j : Fin (n+1)) :
      (Real.sqrt (u j):ℂ)*pathPhaseAngleShift W w (j,0) q=
        if j=q.1 then (Real.sqrt (u j):ℂ)*c else 0 := by
    rw [pathPhaseAngleShift_mixedColumn w j q hq]
    by_cases hj : j=q.1 <;> simp [hj,Matrix.diagonal_apply,c]
  have hS : (∑ j∈J, (Real.sqrt (u j):ℂ)*pathPhaseAngleShift W w (j,0) q)=
      (Real.sqrt (u q.1):ℂ)*c := by
    simp only [hTerm,Finset.sum_ite_eq',J,Finset.mem_filter,Finset.mem_univ,true_and,
      show OpenAdjacent q.1 q.1 from Or.inl rfl,ite_true]
  unfold pathPhaseNoiseColumnCorrection
  change (Real.sqrt (u i):ℂ)/(pathProfileWindow u q.1:ℂ)* (∑ j∈J, _)=_
  rw [hS]
  simp [pathAngleNormalMatrix,hi,pathAngleNormalCoefficient]
  change _=c*_
  ring

theorem pathPhaseProjectNoise_angleShift_mixedColumn (u t : Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℂ) (i : Fin (n+1)) (q : PathPhaseSite W n) (hq : q.2≠0) :
    pathPhaseProjectNoise u t (pathPhaseAngleShift W w) (i,0) q=
      pathPhaseTransverseMean W u t w (i,0) q := by
  by_cases hi : OpenAdjacent i q.1
  · simp only [pathPhaseProjectNoise,Matrix.of_apply,hi,ite_true,hq,ite_false,
      pathPhaseNoiseColumnCorrection_angleShift u w i q hq hi,pathPhaseAngleShift_mixedColumn w i q hq,
      pathPhaseTransverseMean_mixedColumn_formula u t w i q hq,pathAngleProjectedMatrix,
      Matrix.sub_apply,mul_sub]
  · rw [pathPhaseProjectNoise_supported _ _ _ _ _ hi,
      pathPhaseTransverseMean_mixedColumn_supported _ _ _ _ _ hq hi]

theorem pathPhaseTransverseMean_transpose (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) :
    (pathPhaseTransverseMean W u t w)ᵀ=pathPhaseTransverseMean W t u w := by
  have hD : (pathPhaseFixedMean W n)ᵀ=pathPhaseFixedMean W n := by
    unfold pathPhaseFixedMean
    exact Matrix.diagonal_transpose _
  ext p q
  simp only [pathPhaseTransverseMean,Matrix.transpose_apply,Matrix.add_apply,Matrix.sum_apply]
  have hMean : pathPhaseFixedMean W n q p=pathPhaseFixedMean W n p q := congrArg (fun A ↦ A p q) hD
  rw [hMean]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [pathPhaseVertexMean,pathPhaseVertexColumn,pathPhaseVertexRow,pathPhaseVertexDiagonal,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  ring

theorem pathPhaseProjectNoise_angleShift (u t : Fin (n+1) → ℝ) (w : Fin (n+1) → ℂ) :
    pathPhaseProjectNoise u t (pathPhaseAngleShift W w)=pathPhaseTransverseMean W u t w := by
  ext p q
  by_cases hp : p.2=0
  · have hep : p=(p.1,0) := Prod.ext rfl hp
    by_cases hq : q.2=0
    · have heq : q=(q.1,0) := Prod.ext rfl hq
      rw [hep,heq,pathPhaseProjectNoise_amplitude_zero,pathPhaseTransverseMean_amplitude_zero]
    · rw [hep,pathPhaseProjectNoise_angleShift_mixedColumn _ _ _ _ _ hq]
  · by_cases hq : q.2=0
    · have heq : q=(q.1,0) := Prod.ext rfl hq
      rw [heq]
      change (pathPhaseProjectNoise u t (pathPhaseAngleShift W w))ᵀ (q.1,0) p=
        (pathPhaseTransverseMean W u t w)ᵀ (q.1,0) p
      rw [pathPhaseProjectNoise_transpose,pathPhaseAngleShift_transpose,pathPhaseTransverseMean_transpose]
      exact pathPhaseProjectNoise_angleShift_mixedColumn t u w q.1 p hp
    · have hr (j : Fin (n+1)) : pathPhaseProjectedCornerVector W u j p=0 :=
        ite_eq_right hp
      have hs (j : Fin (n+1)) : pathPhaseProjectedCornerVector W t j q=0 :=
        ite_eq_right hq
      have hV (j : Fin (n+1)) :
          pathPhaseVertexMean W u t j (w j) (Real.sqrt (1-‖w j‖^2)) p q=
            if p=(j,1) ∧ q=(j,1) then -conj (w j) else 0 := by
        simp only [pathPhaseVertexMean,pathPhaseVertexColumn,pathPhaseVertexRow,pathPhaseVertexDiagonal,
          Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
          hr,hs,zero_mul,mul_zero,add_zero,zero_sub]
        by_cases h₁ : p=(j,1) <;> by_cases h₂ : q=(j,1) <;>
          simp [h₁,h₂,pathPhaseSpecialVector]
      simp only [pathPhaseTransverseMean,Matrix.add_apply,Matrix.sum_apply,hV]
      have hN : pathPhaseProjectNoise u t (pathPhaseAngleShift W w) p q=pathPhaseAngleShift W w p q := by
        by_cases ha : OpenAdjacent p.1 q.1
        · simp [pathPhaseProjectNoise,ha,hp,hq]
        · rw [pathPhaseProjectNoise_supported _ _ _ _ _ ha,pathPhaseAngleShift_supported _ _ _ ha]
      rw [hN,pathPhaseAngleShift_apply]
      have hv₁ (i : Fin (W+2)) (hi₀ : i≠0) (hi₁ : i≠1) : 2 ≤ i.val := by
        have h0 : i.val≠0 := fun h ↦ hi₀ (Fin.ext h)
        have h1 : i.val≠1 := fun h ↦ hi₁ (Fin.ext (by simpa using h))
        omega
      obtain ⟨i,a⟩ := p
      obtain ⟨j,b⟩ := q
      simp only [Prod.mk.injEq,Prod.fst,Prod.snd] at *
      by_cases hij : i=j
      · subst j
        rw [if_pos rfl,jointAngleBlock_apply,ite_eq_right hp,Finset.sum_eq_single i]
        · by_cases ha : a=1 <;> by_cases hb : b=1 <;>
            simp [hq,ha,hb,pathPhaseFixedMean,Matrix.diagonal_apply,hv₁ a hp,
              show ¬ 2 ≤ (1:Fin (W+2)).val by simp,eq_comm]
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      · have hS : (∑ k : Fin (n+1), if (i=k ∧ a=1) ∧ (j=k ∧ b=1) then -conj (w k) else 0)=0 := by
          apply Finset.sum_eq_zero
          intro k _
          split
          · rename_i h
            exact False.elim (hij (h.1.1.trans h.2.1.symm))
          · rfl
        rw [ite_eq_right hij,hS]
        simp [pathPhaseFixedMean,Matrix.diagonal_apply,hij]

end NHBandPoisson
