module

public import NHBandPoisson.JointPhaseAngleShift
public import NHBandPoisson.JointPhaseNormalizedProfileOverlap
public import NHBandPoisson.OpenJointProjectiveMark

/-! The block angles and profile masses of two unit lines determine
their overlap and the aligned Gaussian constraints. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def pathPhaseBlockDirection (v : BandVector W (n+1)) (j : Fin (n+1)) : Fin W → ℂ :=
  normalizedGaussianDirection (fun i ↦ v (j,i))

noncomputable def pathPhaseBlockAngles (l r : BandVector W (n+1)) (j : Fin (n+1)) : ℂ :=
  directionInner (pathPhaseBlockDirection l j) (pathPhaseBlockDirection r j)

theorem blockMass_eq_directionLengthSq (v : BandVector W (n+1)) (j : Fin (n+1)) :
    blockMass v j=directionLengthSq (fun i ↦ v (j,i)) := rfl

theorem totalMass_eq_directionLengthSq (v : BandVector W (n+1)) :
    totalMass v=directionLengthSq v := by
  unfold totalMass blockMass directionLengthSq
  exact (Fintype.sum_prod_type (fun p : Site W (n+1) ↦ ‖v p‖^2)).symm

theorem pathPhaseBlockDirection_unit (v : BandVector W (n+1)) (j : Fin (n+1))
    (hv : 0<blockMass v j) :
    directionLengthSq (pathPhaseBlockDirection v j)=1 := by
  apply directionLengthSq_normalizedGaussianDirection
  intro hn
  rw [blockMass_eq_directionLengthSq,hn] at hv
  simp [directionLengthSq] at hv

theorem pathPhaseBlockDirection_scale (v : BandVector W (n+1)) (j : Fin (n+1)) (hv : 0<blockMass v j) :
    (Real.sqrt (blockMass v j):ℂ) • pathPhaseBlockDirection v j=(fun i ↦ v (j,i)) := by
  apply sqrt_directionLengthSq_smul_normalizedGaussianDirection
  intro h
  rw [blockMass_eq_directionLengthSq,h] at hv
  simp [directionLengthSq] at hv

theorem pathPhaseOverlap_eq_blockAngles (l r : BandVector W (n+1))
    (hu : ∀ j,0<blockMass l j) (ht : ∀ j,0<blockMass r j) :
    (∑ p,conj (l p)*r p)=∑ j, (Real.sqrt (blockMass l j*blockMass r j):ℂ)*pathPhaseBlockAngles l r j := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have hL (i : Fin W) : l (j,i)=(Real.sqrt (blockMass l j):ℂ)*pathPhaseBlockDirection l j i :=
    (congrFun (pathPhaseBlockDirection_scale l j (hu j)) i).symm
  have hR (i : Fin W) : r (j,i)=(Real.sqrt (blockMass r j):ℂ)*pathPhaseBlockDirection r j i :=
    (congrFun (pathPhaseBlockDirection_scale r j (ht j)) i).symm
  simp_rw [hL,hR,map_mul,Complex.conj_ofReal]
  rw [Real.sqrt_mul (hu j).le,Complex.ofReal_mul,pathPhaseBlockAngles,directionInner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pathPhaseOverlap_normalized_eq_blockAngles (l r : BandVector W (n+1))
    (hu : ∀ j,0<blockMass l j) (ht : ∀ j,0<blockMass r j) :
    let u := blockMass l
    let t := blockMass r
    ‖∑ p,conj (l p)*r p‖^2/pathPhaseProfileScale u t =
      ‖∑ j,pathPhaseProfileAmplitude u t j*pathPhaseBlockAngles l r j‖^2 := by
  intro u t
  let S := pathPhaseProfileScale u t
  have hS : 0<S := pathPhaseProfileScale_pos u t hu ht
  rw [pathPhaseOverlap_eq_blockAngles l r hu ht]
  have h (j : Fin (n+1)) :
      pathPhaseProfileAmplitude u t j=(Real.sqrt S:ℂ)⁻¹*(Real.sqrt (u j*t j):ℂ) := by
    rw [pathPhaseProfileAmplitude,Real.sqrt_div (mul_nonneg (hu j).le (ht j).le),Complex.ofReal_div,
      div_eq_mul_inv,mul_comm]
  simp_rw [h,mul_assoc,← Finset.mul_sum,norm_mul,mul_pow]
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt hS.le]
  rw [div_eq_mul_inv,mul_comm]

theorem openSupportedLineMass_eq_blockProfile (l r : BandVector W (n+1)) :
    (∑ p : OpenDirectedEntry W (n+1),‖l p.val.1‖^2*‖r p.val.2‖^2)=
      pathPhaseProfileScale (blockMass l) (blockMass r) := by
  let f (p : Site W (n+1) × Site W (n+1)) := ‖l p.1‖^2*‖r p.2‖^2
  have hSum := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
    (p:=fun p : Site W (n+1) × Site W (n+1) ↦ OpenAdjacent p.1.1 p.2.1) f
  simp only [Finset.subtype_univ] at hSum
  rw [hSum,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  unfold pathPhaseProfileScale blockMass pathProfileWindow
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : OpenAdjacent j k
  · have h' : OpenAdjacent k j := openAdjacent_comm.mp h
    simp only [f,Prod.fst,Prod.snd,h,h',ite_true,Finset.mul_sum]
  · have h' : ¬OpenAdjacent k j := fun hh ↦ h (openAdjacent_comm.mp hh)
    simp [f,h,h']

theorem jointActiveLineMass_eq_blockProfile (hW : 0<W) (l r : Fin (OpenJointScalarCount W (n+1)+1) → ℂ) :
    let e := openJointScalarSiteEquiv W (n+1) hW (Nat.succ_pos _)
    jointActiveLineMass (openJointScalarSupport hW (Nat.succ_pos n)) l r=
      pathPhaseProfileScale (blockMass (l ∘ e.symm)) (blockMass (r ∘ e.symm)) := by
  intro e
  let q := openJointScalarEntryEquiv hW (Nat.succ_pos n)
  let f (p : OpenDirectedEntry W (n+1)) := ‖l (e.symm p.val.1)‖^2*‖r (e.symm p.val.2)‖^2
  have h := q.sum_comp f
  have he : (∑ p, f (q p))=jointActiveLineMass (openJointScalarSupport hW (Nat.succ_pos n)) l r := by
    unfold jointActiveLineMass
    apply Finset.sum_congr rfl
    intro p _
    change ‖l (e.symm (e p.val.1))‖^2*‖r (e.symm (e p.val.2))‖^2=_
    simp only [Equiv.symm_apply_apply]
  rw [← he,h]
  exact openSupportedLineMass_eq_blockProfile (l ∘ e.symm) (r ∘ e.symm)

theorem diagonalBlockMatrix_mulVec_aligned (v : BandVector (W+2) (n+1))
    (hv : ∀ j,0<blockMass v j) (V : Fin (n+1) → Matrix (Fin (W+2)) (Fin (W+2)) ℂ)
    (hV : ∀ j i,V j i 0=pathPhaseBlockDirection v j i) :
    diagonalBlockMatrix V*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude (blockMass v))=v := by
  funext p
  obtain ⟨j,i⟩ := p
  rw [diagonalBlockMatrix_mulVec_block]
  have hs : (fun k ↦ pathPhaseLiftVector W (pathPhaseAlignedAmplitude (blockMass v)) (j,k))=
      (Real.sqrt (blockMass v j):ℂ) • Pi.single (0:Fin (W+2)) 1 := by
    funext k
    by_cases hk : k=0 <;> simp [pathPhaseLiftVector,pathPhaseAlignedAmplitude,Pi.single_apply,hk]
  rw [hs,Matrix.mulVec_smul,Matrix.mulVec_single_one]
  have h := congrFun (pathPhaseBlockDirection_scale v j (hv j)) i
  simpa only [Pi.smul_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply,hV] using h

theorem exists_pathPhaseBlockFrames (l r : BandVector (W+2) (n+1))
    (hu : ∀ j,0<blockMass l j) (ht : ∀ j,0<blockMass r j)
    (hw : ∀ j,‖pathPhaseBlockAngles l r j‖<1) :
    ∃ V U : Fin (n+1) → Matrix (Fin (W+2)) (Fin (W+2)) ℂ,
      (∀ j,(V j)ᴴ*V j=1) ∧ (∀ j,(U j)ᴴ*U j=1) ∧
      (diagonalBlockMatrix V)ᴴ*ᵥl=pathPhaseLiftVector W (pathPhaseAlignedAmplitude (blockMass l)) ∧
      (diagonalBlockMatrix U)ᴴ*ᵥr=pathPhaseLiftVector W (pathPhaseAlignedAmplitude (blockMass r)) ∧
      (diagonalBlockMatrix V)ᴴ*diagonalBlockMatrix U=pathPhaseAngleShift W (pathPhaseBlockAngles l r) := by
  let E := EuclideanSpace ℂ (Fin (W+2))
  have hFrame (j : Fin (n+1)) : ∃ V U : Matrix (Fin (W+2)) (Fin (W+2)) ℂ,
      Vᴴ*V=1 ∧ Uᴴ*U=1 ∧ (∀ i,V i 0=pathPhaseBlockDirection l j i) ∧
      (∀ i,U i 0=pathPhaseBlockDirection r j i) ∧ Vᴴ*U=jointAngleBlock W (pathPhaseBlockAngles l r j) := by
    let L : E := WithLp.toLp 2 (pathPhaseBlockDirection l j)
    let R : E := WithLp.toLp 2 (pathPhaseBlockDirection r j)
    have hL : ‖L‖=1 := by
      have h : ‖L‖^2=1 := (EuclideanSpace.norm_sq_eq L).trans (pathPhaseBlockDirection_unit l j (hu j))
      nlinarith [norm_nonneg L]
    have hR : ‖R‖=1 := by
      have h : ‖R‖^2=1 := (EuclideanSpace.norm_sq_eq R).trans (pathPhaseBlockDirection_unit r j (ht j))
      nlinarith [norm_nonneg R]
    have hA : ⟪L,R⟫_ℂ=pathPhaseBlockAngles l r j := by
      rw [PiLp.inner_apply]
      simp [Complex.inner,pathPhaseBlockAngles,directionInner,mul_comm,L,R]
    obtain ⟨V,U,hV,_,hU,_,hVL,hUR,hVU⟩ := exists_jointAngleFrames W L R hL hR (hA.symm ▸ hw j)
    exact ⟨V,U,hV,hU,hVL,hUR,hVU.trans (congrArg (jointAngleBlock W) hA)⟩
  choose V U hV hU hVl hUr hVU using hFrame
  refine ⟨V,U,hV,hU,?_,?_,?_⟩
  · conv_lhs => rw [← diagonalBlockMatrix_mulVec_aligned l hu V hVl]
    rw [Matrix.mulVec_mulVec,diagonalBlockMatrix_conjTranspose_mul V hV,Matrix.one_mulVec]
  · conv_lhs => rw [← diagonalBlockMatrix_mulVec_aligned r ht U hUr]
    rw [Matrix.mulVec_mulVec,diagonalBlockMatrix_conjTranspose_mul U hU,Matrix.one_mulVec]
  · rw [diagonalBlockMatrix_conjTranspose,diagonalBlockMatrix_mul_diagonalBlockMatrix]
    unfold pathPhaseAngleShift
    rw [funext hVU]

end NHBandPoisson
