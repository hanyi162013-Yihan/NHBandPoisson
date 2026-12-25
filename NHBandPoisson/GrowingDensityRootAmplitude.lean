module

public import NHBandPoisson.OpenPathAmplitudeBasis
public import NHBandPoisson.GrowingDensityRootMass

/-! The variance-one amplitude basis rooted at an arbitrary path block.
Each nonroot block owns the edge leading back toward the root. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

/-- An owned bond uses the component on the far side of the bond. The
root amplitude column and every transverse column are unchanged. -/
def growingDensityRootAmplitudeBasis (r : Fin (n+1)) (a : Fin W) (μ : Fin (n+1)→ℝ) :
    BandMatrix W (n+1) :=
  Matrix.of fun p q ↦
    if q.2=a ∧ q.1≠r then
      if p.2=a ∧ ((p.1≤q.1 ∧ q.1<r) ∨ (r<q.1 ∧ q.1≤p.1)) then (Real.sqrt (μ p.1):ℂ) else 0
    else if p=q then 1 else 0

private def rootBlockDistance (r b : Fin (n+1)) : ℕ :=
  r.val-b.val+(b.val-r.val)

theorem det_growingDensityRootAmplitudeBasis (r : Fin (n+1)) (a : Fin W)
    (μ : Fin (n+1)→ℝ) :
    (growingDensityRootAmplitudeBasis r a μ).det =
      ∏ e : Fin n,(Real.sqrt (μ (r.succAbove e)):ℂ) := by
  let M := growingDensityRootAmplitudeBasis r a μ
  let rank (s : Site W (n+1)) : ℕ ×ₗ (Fin (n+1) ×ₗ Fin W) :=
    toLex (rootBlockDistance r s.1,toLex s)
  have hRank : Function.Injective rank := by
    intro x y h
    exact toLex.injective (congrArg (Prod.snd ∘ ofLex) h)
  let order : LinearOrder (Site W (n+1)) := LinearOrder.lift' rank hRank
  have hTri : @Matrix.IsLowerTriangular _ _ _ order.toLT M := by
    intro p q hpq
    change rank p<rank q at hpq
    have hv : rootBlockDistance r p.1<rootBlockDistance r q.1 ∨
        (rootBlockDistance r p.1=rootBlockDistance r q.1 ∧ toLex p<toLex q) :=
      Prod.Lex.toLex_lt_toLex.mp hpq
    unfold M growingDensityRootAmplitudeBasis
    simp only [Matrix.of_apply]
    split
    · rename_i hcol
      apply ite_eq_right
      rintro ⟨hrow,hsupp⟩
      have hqle : rootBlockDistance r q.1≤rootBlockDistance r p.1 := by
        rcases hsupp with ⟨hp,hq⟩ | ⟨hq,hp⟩
        · change p.1.val≤q.1.val at hp
          change q.1.val<r.val at hq
          unfold rootBlockDistance
          omega
        · change q.1.val≤p.1.val at hp
          change r.val<q.1.val at hq
          unfold rootBlockDistance
          omega
      rcases hv with hlt | ⟨hEq,hPair⟩
      · exact (not_lt_of_ge hqle) hlt
      have hs : p.1=q.1 := by
        apply Fin.ext
        unfold rootBlockDistance at hEq
        rcases hsupp with ⟨hp,hq⟩ | ⟨hq,hp⟩
        · change p.1.val≤q.1.val at hp
          change q.1.val<r.val at hq
          omega
        · change q.1.val≤p.1.val at hp
          change r.val<q.1.val at hq
          omega
      exact (ne_of_lt hPair) (congrArg toLex (Prod.ext hs (hrow.trans hcol.1.symm)))
    · exact ite_eq_right (fun h ↦ (ne_of_lt hpq) (congrArg rank h))
  change M.det=_
  rw [@Matrix.det_of_isLowerTriangular _ _ _ _ _ order M hTri,Fintype.prod_prod_type]
  have hEach (b : Fin (n+1)) :
      (∏ d : Fin W,M (b,d) (b,d))=if b=r then 1 else (Real.sqrt (μ b):ℂ) := by
    rw [Finset.prod_eq_single a]
    · by_cases hb : b=r
      · simp [M,growingDensityRootAmplitudeBasis,hb]
      · have hs : b<r ∨ r<b := lt_or_gt_of_ne hb
        simp [M,growingDensityRootAmplitudeBasis,hb,hs]
    · intro d _ hd
      simp [M,growingDensityRootAmplitudeBasis,hd]
    · simp
  simp_rw [hEach]
  rw [Fin.prod_univ_succAbove _ r]
  simp [Fin.succAbove_ne]

theorem growingDensityRootAmplitudeBasis_anchorRow (r : Fin (n+1)) (a : Fin W)
    (μ : Fin (n+1)→ℝ) :
    growingDensityRootAmplitudeBasis r a μ (r,a)=Pi.single (r,a) (1:ℂ) := by
  funext p
  by_cases hp : p=(r,a)
  · subst p
    simp [growingDensityRootAmplitudeBasis]
  · have hS : ¬((r≤p.1 ∧ p.1<r) ∨ (r<p.1 ∧ p.1≤r)) := by
      rintro (⟨h₁,h₂⟩ | ⟨h₂,h₁⟩) <;> exact (not_lt_of_ge h₁) h₂
    simp [growingDensityRootAmplitudeBasis,hS,Ne.symm hp]

private theorem norm_rootCofactor_mul_of_anchorRow_sq (R T : BandMatrix W (n+1))
    (i j : Site W (n+1)) (hT : T i=Pi.single i (1:ℂ)) :
    ‖(R*T).adjugate i j‖^2=‖R.adjugate i j‖^2*‖T.det‖^2 := by
  let p : BandVector W (n+1) := Pi.single i 1
  have hp : p ᵥ* T=p := by
    unfold p
    rw [Matrix.single_vecMul,one_smul]
    exact hT
  have h : R.updateRow j p * T=(R*T).updateRow j p := by
    rw [Matrix.updateRow_mul,hp]
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply,← h,Matrix.det_mul,norm_mul,mul_pow]

theorem norm_growingDensityRootCofactor_mul_amplitude_sq (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a : Fin W) (j : Site W (n+1))
    (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0≤μ b) :
    ‖(R*growingDensityRootAmplitudeBasis r a μ).adjugate (r,a) j‖^2 =
      ‖R.adjugate (r,a) j‖^2*∏ e : Fin n,μ (r.succAbove e) := by
  rw [norm_rootCofactor_mul_of_anchorRow_sq _ _ _ _ (growingDensityRootAmplitudeBasis_anchorRow r a μ),
    det_growingDensityRootAmplitudeBasis,norm_prod,← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hμ _)]

/-- Standardize the retained columns while keeping the root anchor fixed. -/
def growingDensityRootStandardize (i : Site W (n+1)) (s : ℝ) : BandMatrix W (n+1) :=
  Matrix.diagonal (fun j ↦ if j=i then 1 else (Real.sqrt s:ℂ))

theorem norm_growingDensityRootCofactor_mul_standardize_sq (R : BandMatrix W (n+1))
    (i j : Site W (n+1)) (s : ℝ) (hs : 0≤s) :
    ‖(R*growingDensityRootStandardize i s).adjugate i j‖^2=
      ‖R.adjugate i j‖^2*s^Fintype.card (DeletedSite i) := by
  have hAnchor : growingDensityRootStandardize i s i=Pi.single i (1:ℂ) := by
    funext b
    by_cases hb : b=i
    · subst b
      simp [growingDensityRootStandardize]
    · simp [growingDensityRootStandardize,Ne.symm hb]
  rw [norm_rootCofactor_mul_of_anchorRow_sq _ _ _ _ hAnchor]
  congr 1
  have hProd : (∏ b : Site W (n+1),if b=i then 1 else (Real.sqrt s:ℂ)) =
      (Real.sqrt s:ℂ)^Fintype.card (DeletedSite i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hEr : Finset.univ.erase i=Finset.univ.filter (·≠i) := by ext b; simp
    simp only [ite_true,mul_one]
    rw [hEr]
    have he := Finset.prod_subtype_eq_prod_filter (s:=Finset.univ) (p:=(·≠i))
      (fun b ↦ if b=i then 1 else (Real.sqrt s:ℂ))
    rw [← he,Finset.subtype_univ]
    have hEach (b : DeletedSite i) : (if b.val=i then 1 else (Real.sqrt s:ℂ))=(Real.sqrt s:ℂ) :=
      ite_eq_right b.property
    simp_rw [hEach,Finset.prod_const,Finset.card_univ]
  unfold growingDensityRootStandardize
  rw [Matrix.det_diagonal,hProd,norm_pow,← pow_mul,mul_comm _ 2,pow_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hs]

/-- The squared cofactor acquires the same normalization multiplier
for the distinguished and transverse deleted rows at the root. -/
theorem norm_growingDensityRootCofactor_normalized_sq (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a d : Fin W) (s : ℝ) (hs : 0≤s)
    (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0≤μ b) :
    ‖kernelAnchoredRowCofactor
      (R*growingDensityRootAmplitudeBasis r a μ*growingDensityRootStandardize (r,a) s) (r,a) d‖^2 =
      (s^Fintype.card (DeletedSite ((r,a):Site W (n+1)))*(∏ e : Fin n,μ (r.succAbove e)))*
        ‖kernelAnchoredRowCofactor R (r,a) d‖^2 := by
  unfold kernelAnchoredRowCofactor
  rw [norm_growingDensityRootCofactor_mul_standardize_sq _ _ _ _ hs,
    norm_growingDensityRootCofactor_mul_amplitude_sq _ _ _ _ _ hμ]
  ring

end NHBandPoisson
