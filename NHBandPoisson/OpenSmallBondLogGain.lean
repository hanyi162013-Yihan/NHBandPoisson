module

public import NHBandPoisson.OpenBondCutInterval
public import NHBandPoisson.OpenBondEventBlockLog

/-! A small interior bond improves the upper bound on the expected
endpoint logarithm on any bond-size event where it is small. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W n p q : ℕ}

noncomputable def openEndpointLog (z : ℂ) (A : BandMatrix W (n+1)) : ℝ :=
  Real.log (Real.sqrt (matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ 0 (Fin.last n))))

theorem openBondEvent_logFullBlock_le (hW : 0<W) (z : ℂ)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S) (b c : Fin (n+1)) (hbc : b≠c) (j : Fin W) :
    let μ := openMatrixLaw W (n+1)
    let f (A : BandMatrix W (n+1)) :=
      Real.log (Real.sqrt (matrixSquareMass (extractBlock (shiftedBandMatrix A z)⁻¹ b c)))
    Integrable f (μ.restrict S) ∧
      (∫ A in S, f A ∂μ)≤openBondEventBlockLogBound j*(μ S).toReal := by
  have h := openBondEvent_logIntervalBlock_le hW z S hS 0 (show 0+(n+1)≤n+1 by simp) b c hbc j
  simp only [shiftedPrincipalSubmatrix_full] at h
  exact h

theorem openBondEvent_endpointLog_le (hW : 0<W) (hn : 0<n) (z : ℂ)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S) (j : Fin W) :
    let μ := openMatrixLaw W (n+1)
    Integrable (openEndpointLog z) (μ.restrict S) ∧
      (∫ A in S, openEndpointLog z A ∂μ)≤openBondEventBlockLogBound j*(μ S).toReal := by
  have h : (0 : Fin (n+1))≠Fin.last n := by
    intro h'
    have hv := congrArg Fin.val h'
    change 0=n at hv
    omega
  exact openBondEvent_logFullBlock_le hW z S hS 0 (Fin.last n) h j

theorem openBondEvent_endpointLog_le_at_smallBond (hW : 0<W) (z : ℂ)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S)
    (hp : 0<p) (hq : 0<q) (hPQ : (p+1)+(q+1)=n+1) (j : Fin W)
    {t : ℝ} (ht : 0<t)
    (hSmall : ∀ A∈S, openBondSquareProfile A (⟨p,by omega⟩ : Fin n)≤t^2) :
    (∫ A in S, openEndpointLog z A ∂openMatrixLaw W (n+1))≤
      (2*openBondEventBlockLogBound j+Real.log t)*((openMatrixLaw W (n+1)) S).toReal := by
  let μ := openMatrixLaw W (n+1)
  let ν := μ.restrict S
  let k : Fin n := ⟨p,by omega⟩
  let eL := boxIntervalBlockEmbedding 0 (show 0+(p+1)≤n+1 by omega)
  let eR := boxIntervalBlockEmbedding (p+1) hPQ.le
  let E := boxIntervalSiteEmbedding W 0 (show 0+(p+1)≤n+1 by omega)
  let A₁ (A : BandMatrix W (n+1)) := shiftedPrincipalSubmatrix E z A
  let T (A : BandMatrix W (n+1)) := shiftedBandMatrix A z
  let L (A : BandMatrix W (n+1)) := extractBlock (A₁ A)⁻¹ 0 (Fin.last p)
  let R (A : BandMatrix W (n+1)) := extractBlock (T A)⁻¹ k.succ (Fin.last n)
  let B (A : BandMatrix W (n+1)) := extractBlock A k.castSucc k.succ
  let f (A : BandMatrix W (n+1)) := Real.log (Real.sqrt (matrixSquareMass (L A)))
  let g (A : BandMatrix W (n+1)) := Real.log (Real.sqrt (matrixSquareMass (R A)))
  have heL0 : eL 0=0 := Fin.ext rfl
  have heLl : eL (Fin.last p)=k.castSucc := by apply Fin.ext; exact Nat.zero_add p
  have heR0 : eR 0=k.succ := by apply Fin.ext; rfl
  have heRl : eR (Fin.last q)=Fin.last n := by
    apply Fin.ext
    change p+1+q=n
    omega
  have hneL : (0 : Fin (p+1))≠Fin.last p := by
    intro he
    have h := congrArg Fin.val he
    change 0=p at h
    omega
  have hneR : k.succ≠Fin.last n := by
    intro he
    have h := congrArg Fin.val he
    change p+1=n at h
    omega
  obtain ⟨hI,_⟩ := openBondEvent_endpointLog_le hW (by omega : 0<n) z S hS j
  obtain ⟨hf,hFB⟩ := openBondEvent_logIntervalBlock_le hW z S hS 0
    (show 0+(p+1)≤n+1 by omega) 0 (Fin.last p) hneL j
  obtain ⟨hg,hGB⟩ := openBondEvent_logFullBlock_le hW z S hS k.succ (Fin.last n) hneR j
  change Integrable f ν at hf
  change Integrable g ν at hg
  have hD : ∀ᵐ A ∂μ, (T A).det≠0 := by
    exact ae_open_det_shift_submatrix_ne_zero hW (Function.Embedding.refl (Site W (n+1))) z
  have hDL : ∀ᵐ A ∂μ, (A₁ A).det≠0 := ae_open_det_shift_submatrix_ne_zero hW E z
  have hNZ := ae_openResolventEntry_ne_zero hW z ((0 : Fin (n+1)),j) (Fin.last n,j)
  have hCut : ∀ᵐ A ∂ν, openEndpointLog z A≤f A+g A+Real.log t := by
    filter_upwards [ae_restrict_of_ae (ae_openMatrixLaw_supported W (n+1)),ae_restrict_of_ae hD,
      ae_restrict_of_ae hDL,ae_restrict_of_ae hNZ,ae_restrict_mem hS.1] with A hA hT hL hNZ hS'
    have hL' : (T A).submatrix E E=A₁ A := submatrix_shiftedBandMatrix A z E
    have hDiag : ((T A).submatrix E E).det≠0 := by rw [hL']; exact hL
    have h := extractBlock_inv_openCut_step_interval hPQ (T A)
      (openPathSupportedMatrix_shift A hA z) hT hDiag (0 : Fin (p+1)) (Fin.last q)
    change extractBlock (T A)⁻¹ (eL 0) (eR (Fin.last q)) =
      -(extractBlock ((T A).submatrix E E)⁻¹ 0 (Fin.last p)*
        extractBlock (T A) (eL (Fin.last p)) (eR 0)*extractBlock (T A)⁻¹ (eR 0) (eR (Fin.last q))) at h
    rw [heL0,heRl,heLl,heR0,hL'] at h
    have hBne : k.castSucc≠k.succ := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    rw [extractBlock_shiftedBandMatrix_of_ne A z hBne] at h
    change extractBlock (T A)⁻¹ 0 (Fin.last n)=-(L A*B A*R A) at h
    have hmB : matrixSquareMass (B A)≤t^2 :=
      (le_max_left _ _).trans (hSmall A hS')
    let G := extractBlock (T A)⁻¹ 0 (Fin.last n)
    have hG : 0<matrixSquareMass G :=
      (sq_pos_of_pos (norm_pos_iff.mpr hNZ)).trans_le (norm_sq_le_matrixSquareMass G j j)
    have hm : matrixSquareMass G≤matrixSquareMass (L A)*t^2*matrixSquareMass (R A) := by
      unfold G
      rw [h,matrixSquareMass_neg]
      exact (matrixSquareMass_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((matrixSquareMass_mul_le _ _).trans (mul_le_mul_of_nonneg_left hmB (matrixSquareMass_nonneg _)))
        (matrixSquareMass_nonneg _))
    have hLs := Real.sqrt_nonneg (matrixSquareMass (L A))
    have hRs := Real.sqrt_nonneg (matrixSquareMass (R A))
    have hs : Real.sqrt (matrixSquareMass G)≤
        Real.sqrt (matrixSquareMass (L A))*t*Real.sqrt (matrixSquareMass (R A)) := by
      have hs := Real.sqrt_le_sqrt hm
      rw [Real.sqrt_mul (mul_nonneg (matrixSquareMass_nonneg _) (sq_nonneg t)),
        Real.sqrt_mul (matrixSquareMass_nonneg _),Real.sqrt_sq ht.le] at hs
      exact hs
    have hProd := (Real.sqrt_pos_of_pos hG).trans_le hs
    have hLp : 0<Real.sqrt (matrixSquareMass (L A)) :=
      lt_of_le_of_ne hLs (fun he ↦ hProd.ne' (by rw [← he,zero_mul,zero_mul]))
    have hRp : 0<Real.sqrt (matrixSquareMass (R A)) :=
      lt_of_le_of_ne hRs (fun he ↦ hProd.ne' (by rw [← he,mul_zero]))
    have hLog := Real.log_le_log (Real.sqrt_pos_of_pos hG) hs
    rw [Real.log_mul (mul_ne_zero hLp.ne' ht.ne') hRp.ne',Real.log_mul hLp.ne' ht.ne'] at hLog
    change Real.log (Real.sqrt (matrixSquareMass G))≤_
    unfold f g
    linarith
  let c (A : BandMatrix W (n+1)) := Real.log t
  have hc : Integrable c ν := integrable_const _
  have hComb := integral_mono_ae hI ((hf.add hg).add hc) hCut
  calc
    _ ≤ ∫ A, (f+g+c) A ∂ν := hComb
    _ = (∫ A, (f+g) A ∂ν)+(∫ A, c A ∂ν) := integral_add (hf.add hg) hc
    _ = (∫ A, f A ∂ν)+(∫ A, g A ∂ν)+Real.log t*(μ S).toReal := by
      congr 1
      · exact integral_add hf hg
      · unfold c
        rw [integral_const,Measure.real,show ν Set.univ=μ S from Measure.restrict_apply_univ S,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      change (∫ A, f A ∂ν)≤openBondEventBlockLogBound j*(μ S).toReal at hFB
      change (∫ A, g A ∂ν)≤openBondEventBlockLogBound j*(μ S).toReal at hGB
      linarith

end NHBandPoisson
