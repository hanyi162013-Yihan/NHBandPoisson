module

public import NHBandPoisson.JointOpenSitePivots
public import NHBandPoisson.CrossoverRankOneSpatialShift

/-! The spatially pinned row constraints admit a supported witness
whose ordinary characteristic polynomial has a simple zero. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

theorem exists_crossoverArcSupportedOrdinaryWitness {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (v : Site W L→ℂ) (hv : ∀ i,v i≠0) :
    ∃ Y : BandMatrix W L, (∀ i j,¬Adjacent i.1 j.1 → Y i j=0) ∧ Y *ᵥ v=0 ∧ Y.charpoly.coeff 1≠0 := by
  let n := L*W-1
  let E : Fin (n+1) ≃ Site W L := openJointScalarSiteEquiv W L hW hL
  let w := v ∘ E
  let M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := fun i ↦
    Fin.lastCases (fun _ ↦ 0) (fun r j ↦ (if j=r.castSucc then 1 else 0)-
      (if j=r.succ then w r.castSucc/w r.succ else 0)) i
  have hOrder (i : Fin n) : i.castSucc < i.succ := by simp [Fin.lt_def]
  have hPin : M *ᵥ w=0 := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [M,Matrix.mulVec,dotProduct]
    | cast i =>
      simp only [M,Fin.lastCases_castSucc,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,
        ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply]
      have hw : w i.succ≠0 := hv (E i.succ)
      rw [div_mul_cancel₀ _ hw,sub_self]
  have hTri (x : ℂ) : (Matrix.scalar (Fin (n+1)) x-M).IsUpperTriangular := by
    intro i j hij
    have hne : i≠j := ne_of_gt hij
    change Matrix.scalar (Fin (n+1)) x i j-M i j=0
    rw [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ hne,zero_sub]
    induction i using Fin.lastCases with
    | last => simp [M]
    | cast i =>
      have hS : j≠i.succ := ne_of_lt (hij.trans (hOrder i))
      simp [M,hne.symm,hS]
  have hPoly : M.charpoly=Polynomial.X*(Polynomial.X-1)^n := by
    apply Polynomial.funext
    intro x
    have hLast : (Matrix.scalar (Fin (n+1)) x-M) (Fin.last n) (Fin.last n)=x := by
      rw [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
      simp [M]
    have hCast (i : Fin n) : (Matrix.scalar (Fin (n+1)) x-M) i.castSucc i.castSucc=x-1 := by
      rw [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply_eq]
      simp [M,ne_of_lt (hOrder i)]
    rw [Matrix.eval_charpoly,Matrix.det_of_isUpperTriangular (hTri x),Fin.prod_univ_castSucc]
    simp only [hLast,hCast,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_one,mul_comm]
  have hCoeff : M.charpoly.coeff 1≠0 := by
    rw [hPoly,show (1:ℕ)=0+1 by rfl,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero]
    simp
  let Y := M.submatrix E.symm E.symm
  refine ⟨Y,?_,?_,?_⟩
  · intro i j hij
    let t := E.symm j
    change M (E.symm i) t=0
    generalize hs : E.symm i=s
    have hn : s≠t := by
      rintro h
      have he := E.symm.injective (hs.trans h)
      subst j
      exact hij (Or.inl rfl)
    induction s using Fin.lastCases with
    | last => simp [M]
    | cast r =>
      have ht : t≠r.succ := by
        intro h
        have hi : E r.castSucc=i := (congrArg E hs.symm).trans (E.apply_symm_apply i)
        have hj : E r.succ=j := (congrArg E h).symm.trans (E.apply_symm_apply j)
        apply hij
        rw [← hi,← hj]
        exact openAdjacent_adjacent (openAdjacent_openJointScalarSiteEquiv_succ W L hW hL r)
      simp [M,hn.symm,ht]
  · funext i
    have h := congrFun hPin (E.symm i)
    change (∑ j : Site W L,M (E.symm i) (E.symm j)*v j)=0
    rw [← E.sum_comp]
    simpa [Matrix.mulVec,dotProduct,w] using h
  · change (Matrix.reindex E E M).charpoly.coeff 1≠0
    rwa [Matrix.charpoly_reindex]

end NHBandPoisson
