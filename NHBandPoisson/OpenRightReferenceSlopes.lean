module

public import NHBandPoisson.OpenKernelReferenceFactors
public import NHBandPoisson.OpenPathIncrementMeasure

/-! Relative slopes for the path comparison terms in Appendix C,
with the spectral row allowed in any block. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def openRightSpectralMassAdjustment (x : Fin n → ℝ) (s : Fin (n+1)) : ℝ :=
  Real.exp (openPathPrefixLog x s-∑ e,x e)/openPathVertexRatio x (Fin.last n)

theorem openRightSpectralMassAdjustment_pos (x : Fin n → ℝ) (s : Fin (n+1)) :
    0<openRightSpectralMassAdjustment x s :=
  div_pos (Real.exp_pos _) (openPathVertexRatio_pos _ _)

theorem openRightSpectralMassAdjustment_mul_prefactor (x : Fin n → ℝ) (s : Fin (n+1)) :
    openRightSpectralMassAdjustment x s*openPathPrefactorMass x =
      Real.exp (openPathPrefixLog x s-(∑ e,x e)/2) := by
  unfold openRightSpectralMassAdjustment openPathPrefactorMass
  have hR := (openPathVertexRatio_pos x (Fin.last n)).ne'
  rw [mul_comm (Real.exp ((∑ i,x i)/2)),← mul_assoc,div_mul_cancel₀ _ hR,← Real.exp_add]
  congr 1
  ring

theorem openRightSpectralMassAdjustment_le (x y : Fin n → ℝ) (s : Fin (n+1)) :
    openRightSpectralMassAdjustment x s≤Real.exp (2*∑ e,|x e-y e|)*openRightSpectralMassAdjustment y s := by
  let A (x : Fin n → ℝ) := openPathPrefixLog x s-∑ e,x e
  let D := ∑ e,|x e-y e|
  let R (x : Fin n → ℝ) := openPathVertexRatio x (Fin.last n)
  have hA (z : Fin n → ℝ) : A z=∑ e,if e.val<s.val then 0 else -z e := by
    unfold A openPathPrefixLog
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split <;> simp_all
  have hD : A x-A y≤D := by
    rw [hA x,hA y,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : e.val<s.val
    · simp only [ite_eq_left he,sub_self]; exact abs_nonneg _
    · simp only [ite_eq_right he]
      linarith only [neg_le_abs (x e-y e)]
  have hExp : Real.exp (A x)≤Real.exp D*Real.exp (A y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hD])
  have hx : 0<R x := openPathVertexRatio_pos _ _
  have hy : 0<R y := openPathVertexRatio_pos _ _
  have hR : R y≤Real.exp D*R x := by
    simpa only [R,D,abs_sub_comm] using openPathVertexRatio_le y x (Fin.last n)
  change Real.exp (A x)/R x≤Real.exp (2*D)*(Real.exp (A y)/R y)
  rw [two_mul,Real.exp_add]
  apply (div_le_iff₀ hx).mpr
  have hRatio : 1≤Real.exp D*R x/R y := (le_div_iff₀ hy).mpr (by simpa only [one_mul] using hR)
  calc
    _ ≤ Real.exp D*Real.exp (A y) := hExp
    _ ≤ (Real.exp D*Real.exp (A y))*(Real.exp D*R x/R y) :=
      le_mul_of_one_le_right (by positivity) hRatio
    _ = _ := by ring

noncomputable def openRightReferenceTerm (x : Fin n → ℝ) (s : Fin (n+1))
    (q : ℝ) (E : Fin (n+1) → Finset (Fin 3)) (β : Fin (n+1) → ℝ) : ℝ :=
  openRightSpectralMassAdjustment x s*openPathReferenceTerm x q E β

theorem openRightReferenceTerm_pos (x : Fin n → ℝ) (s : Fin (n+1)) {q : ℝ} (hq : 0≤q)
    {E : Fin (n+1) → Finset (Fin 3)} {β : Fin (n+1) → ℝ}
    (hE : ∀ b, 1∉E b) (hβ : ∀ b, 0≤β b) :
    0<openRightReferenceTerm x s q E β :=
  mul_pos (openRightSpectralMassAdjustment_pos _ _) (openPathReferenceTerm_pos _ hq hE hβ)

theorem openRightReferenceTerm_le (x y : Fin n → ℝ) (s : Fin (n+1)) {q : ℝ} (hq : 0≤q)
    {E : Fin (n+1) → Finset (Fin 3)} {β : Fin (n+1) → ℝ}
    (hE : ∀ b, 1∉E b) (hβ : ∀ b, 0≤β b) :
    openRightReferenceTerm x s q E β≤Real.exp (18*∑ e,|x e-y e|)*openRightReferenceTerm y s q E β := by
  let D := ∑ e,|x e-y e|
  unfold openRightReferenceTerm
  calc
    _≤(Real.exp (2*D)*openRightSpectralMassAdjustment y s)*
        (Real.exp (16*D)*openPathReferenceTerm y q E β) :=
      mul_le_mul (openRightSpectralMassAdjustment_le x y s) (openPathReferenceTerm_le x y hq hE hβ)
        (openPathReferenceTerm_pos _ hq hE hβ).le
        (mul_nonneg (Real.exp_nonneg _) (openRightSpectralMassAdjustment_pos _ _).le)
    _=_ := by
      change _=Real.exp (18*D)*(openRightSpectralMassAdjustment y s*openPathReferenceTerm y q E β)
      rw [show 18*D=2*D+16*D by ring,Real.exp_add]
      ring

theorem openRight_spectral_mass_eq (x : Fin n → ℝ) (s : Fin (n+1)) :
    let μ := pinnedProfileMass (openPathCumulativeLog x)
    μ s * kernelPathBondMassProduct μ / (∏ b, μ b) =
      Real.exp (openPathPrefixLog x s-(∑ e,x e)/2) := by
  let P := openPathPrefixLog x
  have h0 : P 0=0 := by simp [P,openPathPrefixLog]
  have hlast : P (Fin.last n)=∑ e,x e := by
    unfold P openPathPrefixLog
    exact Finset.sum_congr rfl fun e _ ↦ ite_eq_left e.isLt
  have hSum :
      (∑ e : Fin n, (P e.castSucc+P e.succ)/2) - ∑ b,P b =
      -(∑ e,x e)/2 := by
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [Fin.sum_univ_castSucc P,Fin.sum_univ_succ P,h0,hlast]
  dsimp only
  unfold kernelPathBondMassProduct
  simp_rw [pinnedProfileMass_openPathCumulativeLog]
  change Real.exp (P s)*(∏ e : Fin n, Real.sqrt (Real.exp (P e.castSucc)*Real.exp (P e.succ)))/
    (∏ b,Real.exp (P b))=_
  simp_rw [← Real.exp_add,← Real.exp_half]
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add,← Real.exp_sub]
  congr 1
  linarith only [hSum]

end NHBandPoisson
