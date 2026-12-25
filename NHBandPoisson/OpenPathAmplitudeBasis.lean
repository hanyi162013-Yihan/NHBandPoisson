module

public import NHBandPoisson.OpenPathAmplitude
public import Mathlib.Order.Prod.Lex.Basic

/-! The determinant cost of changing the free amplitude columns to path bonds. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- Scale amplitude columns by their square-root masses and take prefixes,
while leaving the last amplitude and all transverse columns unchanged. -/
noncomputable def openPathAmplitudeBasis (a : Fin W) (μ : Fin (n+1) → ℝ) :
    BandMatrix W (n+1) :=
  Matrix.of fun p q ↦
    if q.2 = a ∧ q.1 ≠ Fin.last n then
      if p.2 = a ∧ p.1 ≤ q.1 then (Real.sqrt (μ p.1) : ℂ) else 0
    else if p=q then 1 else 0

theorem det_openPathAmplitudeBasis (a : Fin W) (μ : Fin (n+1) → ℝ) :
    (openPathAmplitudeBasis a μ).det = ∏ e : Fin n, (Real.sqrt (μ e.castSucc) : ℂ) := by
  let I := Fin (n+1) ×ₗ Fin W
  let e : I ≃ Site W (n+1) := ofLex
  let M := openPathAmplitudeBasis a μ
  let K := M.submatrix e e
  have hTri : K.IsUpperTriangular := by
    intro i j h
    change j < i at h
    have hv : (e j).1 < (e i).1 ∨ ((e j).1=(e i).1 ∧ (e j).2 < (e i).2) :=
      Prod.Lex.toLex_lt_toLex.mp h
    unfold K M openPathAmplitudeBasis
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    split
    · rename_i hcol
      have hrow : ¬((e i).2=a ∧ (e i).1 ≤ (e j).1) := by
        intro hrow
        rcases hv with hv | ⟨_,hv⟩
        · exact (not_le.mpr hv) hrow.2
        · rw [hcol.1,hrow.1] at hv
          exact (lt_irrefl _) hv
      rw [ite_eq_right hrow]
    · exact ite_eq_right (fun he ↦ (ne_of_gt h) (e.injective he))
  have hT := Matrix.det_of_isUpperTriangular hTri
  change K.det = ∏ i : I, M (e i) (e i) at hT
  have hK : K.det = M.det := Matrix.det_submatrix_equiv_self e M
  rw [hK,e.prod_comp (fun j ↦ M j j)] at hT
  rw [hT]
  rw [Fintype.prod_prod_type,Fin.prod_univ_castSucc]
  have hLast : (∏ i : Fin W, M (Fin.last n,i) (Fin.last n,i)) = 1 := by
    simp [M,openPathAmplitudeBasis]
  rw [hLast,mul_one]
  apply Finset.prod_congr rfl
  intro b _
  rw [Finset.prod_eq_single a]
  · have hb : b.castSucc ≠ Fin.last n := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castSucc,Fin.val_last] at h'
      exact (ne_of_lt b.isLt) h'
    simp [M,openPathAmplitudeBasis,hb]
  · intro i _ hi
    simp [M,openPathAmplitudeBasis,hi]
  · simp

theorem norm_det_mul_openPathAmplitudeBasis_sq (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 ≤ μ b) :
    ‖(R * openPathAmplitudeBasis a μ).det‖^2 = ‖R.det‖^2 * ∏ e : Fin n, μ e.castSucc := by
  rw [Matrix.det_mul,det_openPathAmplitudeBasis,norm_mul,mul_pow,norm_prod,← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ _)]

theorem mul_openPathAmplitudeBasis_edge (R : BandMatrix W (n+1)) (a : Fin W)
    (μ : Fin (n+1) → ℝ) (r : Site W (n+1)) (e : Fin n) :
    (R * openPathAmplitudeBasis a μ) r (e.castSucc,a) =
      ∑ b : Fin (n+1), if b.val ≤ e.val then R r (b,a) * (Real.sqrt (μ b) : ℂ) else 0 := by
  have he : e.castSucc ≠ Fin.last n := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_last] at hv
    exact (ne_of_lt e.isLt) hv
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single a]
  · by_cases hb : b ≤ e.castSucc
    · have h : b.val ≤ e.val := hb
      simp [openPathAmplitudeBasis,he,hb,h]
    · have h : ¬b.val ≤ e.val := hb
      simp [openPathAmplitudeBasis,he,hb,h]
  · intro j _ hj
    simp [openPathAmplitudeBasis,he,hj]
  · simp

theorem mul_openPathAmplitudeBasis_unchanged (R : BandMatrix W (n+1)) (a : Fin W)
    (μ : Fin (n+1) → ℝ) (r q : Site W (n+1)) (hq : ¬(q.2=a ∧ q.1 ≠ Fin.last n)) :
    (R * openPathAmplitudeBasis a μ) r q = R r q := by
  rw [Matrix.mul_apply,Finset.sum_eq_single q]
  · simp [openPathAmplitudeBasis,hq]
  · intro j _ hj
    simp [openPathAmplitudeBasis,hq,hj]
  · simp

/-- In the changed basis, every retained amplitude entry belongs to
one of the two bonds incident to its output block. -/
theorem mul_openPathAmplitudeBasis_edge_eq_incident (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hR : R *ᵥ alignedVector a μ = 0)
    (hS : ∀ r j, ¬OpenAdjacent r.1 j.1 → R r j = 0)
    (r : Site W (n+1)) (e : Fin n) :
    (R * openPathAmplitudeBasis a μ) r (e.castSucc,a) =
      if r.1=e.succ then R r (e.castSucc,a) * (Real.sqrt (μ e.castSucc) : ℂ)
      else if r.1=e.castSucc then -(R r (e.succ,a) * (Real.sqrt (μ e.succ) : ℂ)) else 0 := by
  rw [mul_openPathAmplitudeBasis_edge]
  exact alignedAmplitudePrefix_eq_incident R a μ hR hS r e

theorem openPathAmplitudeBasis_anchorRow (a : Fin W) (μ : Fin (n+1) → ℝ) :
    openPathAmplitudeBasis a μ (Fin.last n,a) = Pi.single (Fin.last n,a) (1 : ℂ) := by
  funext j
  by_cases hj : j.2=a ∧ j.1≠Fin.last n
  · have hp : ¬ (Fin.last n,a).1 ≤ j.1 := by
      intro h
      have hv : n ≤ j.1.val := h
      apply hj.2
      apply Fin.ext
      have := j.1.isLt
      simp
      omega
    have he : j ≠ (Fin.last n,a) := fun e ↦ hj.2 (congrArg Prod.fst e)
    simp [openPathAmplitudeBasis,hj,hp,Pi.single_eq_of_ne he]
  · by_cases he : j=(Fin.last n,a)
    · subst j
      simp [openPathAmplitudeBasis]
    · simp [openPathAmplitudeBasis,hj,Ne.symm he]

/-- Changing the amplitude basis multiplies each squared row cofactor
by the product of the masses of the unpinned amplitude blocks. -/
theorem norm_anchoredRowCofactor_mul_amplitudeBasis_sq (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 ≤ μ b) (d : Fin W) :
    ‖kernelAnchoredRowCofactor (R * openPathAmplitudeBasis a μ) (Fin.last n,a) d‖^2 =
      ‖kernelAnchoredRowCofactor R (Fin.last n,a) d‖^2 * ∏ e : Fin n, μ e.castSucc := by
  let i : Site W (n+1) := (Fin.last n,a)
  let j : Site W (n+1) := (Fin.last n,d)
  let T := openPathAmplitudeBasis a μ
  let p : BandVector W (n+1) := Pi.single i 1
  have hp : p ᵥ* T = p := by
    unfold p
    rw [Matrix.single_vecMul]
    simp only [one_smul]
    exact openPathAmplitudeBasis_anchorRow a μ
  unfold kernelAnchoredRowCofactor
  change ‖(R*T).adjugate i j‖^2 = ‖R.adjugate i j‖^2 * _
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply]
  have h : R.updateRow j p * T = (R*T).updateRow j p := by
    rw [Matrix.updateRow_mul,hp]
  rw [← h]
  exact norm_det_mul_openPathAmplitudeBasis_sq (R.updateRow j p) a μ hμ

/-- The determinant cost of standardizing every free column to variance
one, with the terminal anchor column kept fixed. -/
theorem norm_anchoredRowCofactor_mul_standardize_sq (R : BandMatrix W (n+1))
    (a : Fin W) (d : Fin W) (s : ℝ) (hs : 0 ≤ s) :
    let i : Site W (n+1) := (Fin.last n,a)
    let T : BandMatrix W (n+1) := Matrix.diagonal (fun j ↦ if j=i then 1 else (Real.sqrt s : ℂ))
    ‖kernelAnchoredRowCofactor (R * T) i d‖^2 =
      ‖kernelAnchoredRowCofactor R i d‖^2 * s^Fintype.card (DeletedSite i) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let j : Site W (n+1) := (Fin.last n,d)
  let T : BandMatrix W (n+1) := Matrix.diagonal (fun j ↦ if j=i then 1 else (Real.sqrt s : ℂ))
  let p : BandVector W (n+1) := Pi.single i 1
  have hp : p ᵥ* T = p := by
    unfold p
    rw [Matrix.single_vecMul,one_smul]
    funext b
    by_cases hb : b=i
    · subst b
      simp [T]
    · simp [T,Ne.symm hb]
  have h : R.updateRow j p * T = (R*T).updateRow j p := by
    rw [Matrix.updateRow_mul,hp]
  change ‖kernelAnchoredRowCofactor (R*T) i d‖^2 = _
  unfold kernelAnchoredRowCofactor
  change ‖(R*T).adjugate i j‖^2 = ‖R.adjugate i j‖^2 * _
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply,← h,Matrix.det_mul,norm_mul,mul_pow]
  congr 1
  have hProd : (∏ b : Site W (n+1), if b=i then 1 else (Real.sqrt s : ℂ)) =
      (Real.sqrt s : ℂ)^Fintype.card (DeletedSite i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hEr : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by ext b; simp
    simp only [ite_true,mul_one]
    rw [hEr]
    have he := Finset.prod_subtype_eq_prod_filter (s := Finset.univ) (p := (· ≠ i))
      (fun b ↦ if b=i then 1 else (Real.sqrt s : ℂ))
    rw [← he,Finset.subtype_univ]
    have hEach (b : DeletedSite i) : (if b.val=i then 1 else (Real.sqrt s : ℂ)) = (Real.sqrt s : ℂ) :=
      ite_eq_right b.property
    simp_rw [hEach,Finset.prod_const,Finset.card_univ]
  unfold T
  rw [Matrix.det_diagonal,hProd,norm_pow,← pow_mul,mul_comm _ 2,pow_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hs]

end NHBandPoisson
