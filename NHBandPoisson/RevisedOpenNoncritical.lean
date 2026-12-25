module

public import NHBandPoisson.PinnedChartNoncritical
public import NHBandPoisson.OpenProjectiveKacRice

/-! Noncriticality of the open pinned chart. The triangular witness
of PinnedChartNoncritical uses only downward or same-block edges. In the
polynomial itself we delete every wrap-around variable. -/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix

namespace NHBandPoisson.RevisedOpen

variable {W L : ℕ}

private def firstSiteParent (hW : 0<W) (r : Site W L) : Site W L :=
  let a : Fin W := ⟨0,hW⟩
  if r.2=a then (⟨r.1.val-1, (Nat.sub_le ..).trans_lt r.1.isLt⟩,a) else (r.1,a)

private theorem firstSiteParent_adjacent (hW : 0<W) (hL : 0<L) (r : Site W L)
    (hr : r≠firstBandSite hW hL) : OpenAdjacent r.1 (firstSiteParent hW r).1 := by
  unfold firstSiteParent
  dsimp only
  split_ifs with ha
  · have hb : 0<r.1.val := by
      by_contra! h
      apply hr
      exact Prod.ext (Fin.ext (by dsimp [firstBandSite]; omega)) ha
    apply Or.inr ∘ Or.inr
    change r.1.val-1+1=r.1.val
    rw [Nat.sub_add_cancel hb]
  · exact Or.inl rfl

private theorem firstSiteParent_rank_lt (hW : 0<W) (hL : 0<L) (r : Site W L)
    (hr : r≠firstBandSite hW hL) :
    finProdFinEquiv (firstSiteParent hW r)<finProdFinEquiv r := by
  unfold firstSiteParent
  dsimp only
  split_ifs with ha
  · have hb : 0<r.1.val := by
      by_contra! h
      apply hr
      exact Prod.ext (Fin.ext (by dsimp [firstBandSite]; omega)) ha
    change 0+W*(r.1.val-1)<r.2.val+W*r.1.val
    have hWmul : W*(r.1.val-1)<W*r.1.val := Nat.mul_lt_mul_of_pos_left (by omega) hW
    omega
  · have h : 0<r.2.val := Nat.pos_of_ne_zero (fun he ↦ ha (Fin.ext he))
    change 0+W*r.1.val<r.2.val+W*r.1.val
    omega

private theorem exists_pinnedResidualJacobian_det_ne_zero_firstBandSite
    (hW : 0<W) (hL : 0<L) (x : BandVector W L) (hx : x∈pinnedDomain (firstBandSite hW hL)) :
    ∃ b : OffDiagonalEntry W L → ℂ,
      (pinnedResidualJacobianMatrix (pinnedMatrix (assembleOpenOffDiagonal b) (firstBandSite hW hL) x)
        (firstBandSite hW hL) x).det≠0 := by
  let i := firstBandSite hW hL
  let v := pinnedVector i x
  let p := firstSiteParent (L:=L) hW
  let Y (r c : Site W L) := if r≠i ∧ c=p r then v r/v c else 0
  let b (e : OffDiagonalEntry W L) := Y e.val.val.1 e.val.val.2
  let O := assembleOpenOffDiagonal b
  have hO (r c : Site W L) : O r c=Y r c := by
    by_cases hr : r=i
    · simp [O,b,Y,hr,assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal]
    by_cases hc : c=p r
    · subst c
      have ha : OpenAdjacent r.1 (p r).1 := firstSiteParent_adjacent hW hL r hr
      have hn : r≠p r := fun h ↦
        (not_lt_of_ge (le_of_eq (congrArg finProdFinEquiv h))) (firstSiteParent_rank_lt hW hL r hr)
      simp [O,b,assembleOpenOffDiagonal,cutPeriodicWrap,ha,assembleOffDiagonal,openAdjacent_adjacent ha,hn]
    · simp [O,b,Y,hc,assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal]
  have hDi (r : Site W L) : O r r=0 := by simp [O,assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal]
  have hv (r : Site W L) : v r≠0 := hx r
  have hAct (r : Site W L) (hr : r≠i) : (O *ᵥ v) r=v r := by
    change ∑ c,O r c*v c=v r
    rw [Finset.sum_eq_single (p r)]
    · rw [hO]
      change (if r≠i ∧ p r=p r then v r/v (p r) else 0)*v (p r)=v r
      rw [ite_eq_left ⟨hr,rfl⟩,div_mul_cancel₀ _ (hv _)]
    · intro c _ hc
      rw [hO]
      change (if r≠i ∧ c=p r then v r/v c else 0)*v c=0
      rw [ite_eq_right (fun h ↦ hc h.2),zero_mul]
    · simp
  let J := pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x
  have hJdiag (r : Site W L) : J r r=-1 := by
    by_cases hr : r=i
    · subst r
      simp [J,pinnedResidualJacobianMatrix_apply]
    · simp [J,pinnedResidualJacobianMatrix_apply,pinnedMatrix,pinnedDiagonal,hr,hDi,hAct r hr,
        div_self (hv r),v]
  let e : Site W L ≃ Fin (L*W) := finProdFinEquiv
  let M := J.submatrix e.symm e.symm
  have hTri : M.IsLowerTriangular := by
    intro r c hrc
    let j := e.symm r
    let k := e.symm c
    have hIndex : e j<e k := by simpa [j,k] using hrc
    have hk : k≠i := by
      intro h
      have h0 : (e i).val=0 := rfl
      rw [h] at hIndex
      change (e j).val<(e i).val at hIndex
      omega
    have hjk : j≠k := fun h ↦ (ne_of_lt hIndex) (congrArg e h)
    change J j k=0
    change pinnedResidualJacobianMatrix (pinnedMatrix O i x) i x j k=0
    rw [pinnedResidualJacobianMatrix_apply,ite_eq_right hk]
    have hP : ¬(j≠i ∧ k=p j) := by
      rintro ⟨hj,h⟩
      rw [h] at hIndex
      exact (not_lt_of_ge hIndex.le) (firstSiteParent_rank_lt hW hL j hj)
    simp [pinnedMatrix,Matrix.add_apply,hjk,hO,Y,hP]
  refine ⟨b,?_⟩
  change J.det≠0
  have he : M.det=J.det := Matrix.det_submatrix_equiv_self e.symm J
  rw [← he]
  exact hTri.det_ne_zero_iff.mpr (fun r ↦ by
    change J (e.symm r) (e.symm r)≠0
    rw [hJdiag]
    exact neg_ne_zero.mpr one_ne_zero)

set_option maxHeartbeats 1350000 in
theorem ae_open_noncritical
    (hW : 0<W) (hL : 0<L) (x : BandVector W L) (hx : x∈pinnedDomain (firstBandSite hW hL)) :
    ∀ᵐ b ∂offDiagonalLaw W L,
      (pinnedResidualJacobianMatrix (pinnedMatrix (assembleOpenOffDiagonal b) (firstBandSite hW hL) x)
        (firstBandSite hW hL) x).det≠0 := by
  classical
  let i := firstBandSite hW hL
  let v := pinnedVector i x
  let P := MvPolynomial (OffDiagonalEntry W L) ℂ
  let O : Matrix (Site W L) (Site W L) P := fun r c ↦
    if h : OpenAdjacent r.1 c.1 then
      if he : r≠c then MvPolynomial.X ⟨⟨(r,c),openAdjacent_adjacent h⟩,he⟩ else 0
    else 0
  let J : Matrix (Site W L) (Site W L) P := fun r c ↦
    if c=i then MvPolynomial.C (-(v r))
    else if r=c then -(∑ j,O r j*MvPolynomial.C (v j/v r)) else O r c
  have hO (b : OffDiagonalEntry W L → ℂ) (r c : Site W L) :
      MvPolynomial.eval b (O r c)=assembleOpenOffDiagonal b r c := by
    by_cases h : OpenAdjacent r.1 c.1
    · by_cases e : r=c
      · subst c
        simp [O,assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal,h]
      · simp [O,assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal,h,e,openAdjacent_adjacent h]
    · simp [O,assembleOpenOffDiagonal,cutPeriodicWrap,h]
  have hJ (b : OffDiagonalEntry W L → ℂ) :
      J.map (MvPolynomial.eval b)=pinnedResidualJacobianMatrix
        (pinnedMatrix (assembleOpenOffDiagonal b) i x) i x := by
    ext r c
    change MvPolynomial.eval b (J r c)=_
    rw [pinnedResidualJacobianMatrix_apply]
    by_cases hc : c=i
    · simp [J,hc,v]
    · by_cases he : r=c
      · subst c
        have hD : assembleOpenOffDiagonal b r r=0 := by simp [assembleOpenOffDiagonal,cutPeriodicWrap,assembleOffDiagonal]
        simp only [J,ite_eq_right hc,ite_true,map_neg,map_sum,map_mul,
          MvPolynomial.eval_C,hO,pinnedMatrix,Matrix.add_apply,Matrix.diagonal_apply_eq,pinnedDiagonal,hD,
          zero_add,Matrix.mulVec,dotProduct]
        change -(∑ j, assembleOpenOffDiagonal b r j*(v j/v r))=
          x i-(∑ j,assembleOpenOffDiagonal b r j*v j)/v r-x i
        simp_rw [← mul_div_assoc,← Finset.sum_div]
        ring
      · simp [J,hc,he,hO,pinnedMatrix]
  have hEval (b : OffDiagonalEntry W L → ℂ) :
      MvPolynomial.eval b J.det=(pinnedResidualJacobianMatrix
        (pinnedMatrix (assembleOpenOffDiagonal b) i x) i x).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (hJ b)
  obtain ⟨b,hb⟩ := exists_pinnedResidualJacobian_det_ne_zero_firstBandSite hW hL x hx
  have hP : J.det≠0 := by
    intro h
    exact hb (by rw [← hEval b,h,map_zero])
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  change ∀ᵐ b ∂Measure.pi (fun _ : OffDiagonalEntry W L ↦ entryLaw W),
    (pinnedResidualJacobianMatrix (pinnedMatrix (assembleOpenOffDiagonal b) i x) i x).det≠0
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) J.det hP] with b hb
  rwa [← hEval b]

end NHBandPoisson.RevisedOpen
