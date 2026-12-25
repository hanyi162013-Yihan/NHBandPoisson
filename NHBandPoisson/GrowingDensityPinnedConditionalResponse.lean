module

public import NHBandPoisson.GrowingDensityPinnedMarginalLaw
public import NHBandPoisson.GrowingDensityKernelDiskReadout

/-! The radial exponential in the measured pin law becomes the beta
quotient under the normalized joint-law marginal. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def growingDensityPinnedConditionalDiskResponse (k : ℕ) {n : ℕ} (r : Fin (n+1))
    (q : ℝ) (y : Fin n→ℝ) : ℝ :=
  growingDensityRadialBetaResponse k (growingDensityPinnedBranchRatio k r q y)
    (growingDensityIncrementTilt r q y)

theorem measurable_growingDensityPinnedConditionalDiskResponse (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) :
    Measurable (growingDensityPinnedConditionalDiskResponse k r q) :=
  (measurable_growingDensityRadialBetaResponse k).comp
    ((measurable_growingDensityPinnedBranchRatio k r hδ hq hWide).prodMk
      (measurable_growingDensityIncrementTilt r q))

theorem growingDensityPinnedBranchRatio_ge_neg_one (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) (y : Fin n→ℝ) :
    -1≤growingDensityPinnedBranchRatio k r q y := by
  have hw : 12≤δ*((k+2:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hWide
  have hD := growingDensityPinnedBranchPrefactor_pos (by omega) r false hq.1 hδ hq.2 hw y
  have hT := growingDensityPinnedBranchPrefactor_pos (by omega) r true hq.1 hδ hq.2 hw y
  unfold growingDensityPinnedBranchRatio
  linarith [div_nonneg hD.le hT.le]

theorem growingDensityPinnedConditionalDiskResponse_mem_Icc (k : ℕ) {n : ℕ} (r : Fin (n+1))
    {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ)) (hWide : 12≤δ*((k:ℝ)+2)) (y : Fin n→ℝ) :
    growingDensityPinnedConditionalDiskResponse k r q y∈Icc 0 1 := by
  let v := growingDensityPinnedBranchRatio k r q y
  let t := growingDensityIncrementTilt r q y
  have hv : -1≤v := growingDensityPinnedBranchRatio_ge_neg_one k r hδ hq hWide y
  have ht : 0≤t := (growingDensityIncrementTilt_mem_Icc r hq.1 y).1
  refine ⟨(growingDensityRadialBetaResponse_nonneg_and_le k hv ht).1,?_⟩
  have hW : (1:ℝ)≤(k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hN : 0≤1+v/((k:ℝ)+2) := by
    have h := (div_le_div_of_nonneg_right hv (zero_le_one.trans hW))
    have hAux : (1:ℝ)/((k:ℝ)+2)≤1 := div_le_self zero_le_one hW
    rw [neg_div] at h
    linarith
  have hD := growingDensityPinBeta_weight_normalizer_pos (t:=t) k hv
  exact sub_le_self _ (div_nonneg hN hD.le)

private theorem lintegral_growingDensityPinnedJointWeight_laplace (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) (y : Fin n→ℝ) :
    (∫⁻ u in Ioo (0:ℝ) 1,growingDensityPinnedJointWeight k r q y u*
      ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*growingDensityIncrementTilt r q y*u)))=
      ENNReal.ofReal (growingDensityPinnedMarginalWeight k r q y)*
        ENNReal.ofReal (1-growingDensityPinnedConditionalDiskResponse k r q y) := by
  let D := growingDensityPinnedBranchPrefactor (k+2) r false q y
  let T := growingDensityPinnedBranchPrefactor (k+2) r true q y
  let t := growingDensityIncrementTilt r q y
  let E := Real.exp (-((k:ℝ)+2)*openPathPotential (fun _ ↦ q) y)
  let B (u : ℝ) := ENNReal.ofReal (growingDensityPinBeta k u)*
    (ENNReal.ofReal u*ENNReal.ofReal D+ENNReal.ofReal (1-u)*ENNReal.ofReal T)
  have hWide' : 12≤δ*((k+2:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hWide
  have hD : 0<D := growingDensityPinnedBranchPrefactor_pos (by omega) r false hq.1 hδ hq.2 hWide' y
  have hT : 0<T := growingDensityPinnedBranchPrefactor_pos (by omega) r true hq.1 hδ hq.2 hWide' y
  have hB : Measurable B := by unfold B growingDensityPinBeta; fun_prop
  have hE (u : ℝ) :
      growingDensityPinnedJointWeight k r q y u*ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*t*u))=
      ENNReal.ofReal E*B u := by
    unfold growingDensityPinnedJointWeight E B
    push_cast
    let β := ENNReal.ofReal (growingDensityPinBeta k u)
    let M := ENNReal.ofReal u*ENNReal.ofReal D+ENNReal.ofReal (1-u)*ENNReal.ofReal T
    let x := -((k:ℝ)+2)*openPathPotential (fun _ ↦ q) y
    let s := ((k:ℝ)+2)*t*u
    have he : ((k:ℝ)+2)*u*growingDensityIncrementTilt r q y=s := by dsimp [s,t]; ring
    have hn : -((k:ℝ)+2)*t*u = -s := by dsimp [s]; ring
    rw [he,hn]
    change β*ENNReal.ofReal (Real.exp (x+s))*M*ENNReal.ofReal (Real.exp (-s))=
      ENNReal.ofReal (Real.exp x)*(β*M)
    calc
      _ = (ENNReal.ofReal (Real.exp (x+s))*ENNReal.ofReal (Real.exp (-s)))*(β*M) := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,add_neg_cancel_right]
  have hInt : (∫⁻ u in Ioo (0:ℝ) 1,B u)=ENNReal.ofReal (growingDensityBetaBranchIntegral k D T 0) := by
    simpa [B] using lintegral_growingDensityBetaBranch k hD.le hT 0
  have hMass : 0≤growingDensityPinnedMarginalWeight k r q y :=
    (growingDensityPinnedMarginalWeight_pos k r hδ hq hWide y).le
  change (∫⁻ u in Ioo (0:ℝ) 1,growingDensityPinnedJointWeight k r q y u*
    ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*t*u)))=_
  simp_rw [hE]
  rw [lintegral_const_mul _ hB,hInt,← ENNReal.ofReal_mul (Real.exp_nonneg _),← ENNReal.ofReal_mul hMass]
  congr 1
  let v := D/T-1
  let I := growingDensityPinBetaMoment k 0 t+v*growingDensityPinBetaMoment k 1 t
  have hI : I≠0 := (growingDensityPinBeta_weight_normalizer_pos k
    (growingDensityPinnedBranchRatio_ge_neg_one k r hδ hq hWide y)).ne'
  rw [growingDensityBetaBranchIntegral_zero k D T hT.ne']
  unfold growingDensityPinnedMarginalWeight growingDensityPinnedMarginalPrefactor
  change E*(T*(1+v/((k:ℝ)+2)))=
    (E*growingDensityBetaBranchIntegral k D T t)*(1-growingDensityPinnedConditionalDiskResponse k r q y)
  rw [growingDensityBetaBranchIntegral_eq k D T t hT.ne']
  change _=(E*(T*I))*(1-(1-(1+v/((k:ℝ)+2))/I))
  field_simp [hI]
  ring

theorem lintegral_growingDensityOpenPinRadialReadout_eq_betaMarginal (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    let i : Site (k+2) (n+1) := (r,0)
    (∫⁻ A,let v := pinnedRowCandidate A z i
      ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*growingDensityPinTilt z v i*growingDensityPinShare v i))
        ∂openMatrixLaw (k+2) (n+1))=
      ∫⁻ y,ENNReal.ofReal (1-growingDensityPinnedConditionalDiskResponse k r (‖z‖^2) y)
        ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  intro i
  let F (p : (Fin n→ℝ)×ℝ) :=
    ENNReal.ofReal (Real.exp (-((k:ℝ)+2)*growingDensityIncrementTilt r (‖z‖^2) p.1*p.2))
  let G (y : Fin n→ℝ) := ENNReal.ofReal (1-growingDensityPinnedConditionalDiskResponse k r (‖z‖^2) y)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (((measurable_growingDensityIncrementTilt _ _).comp measurable_fst).const_mul _ |>.mul measurable_snd))
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_const.sub
    (measurable_growingDensityPinnedConditionalDiskResponse k r hδ hq hWide))
  have h := lintegral_growingDensityOpenPinRadialReadout_eq_increment_share (by omega : 0<k+2) z i
  simp only [Nat.cast_add,Nat.cast_ofNat] at h
  exact h.trans (lintegral_growingDensityPinnedJoint_collapse k z r hδ hq hWide hF hG
    (lintegral_growingDensityPinnedJointWeight_laplace k r hδ hq hWide))

/-- The actual disk readout is the expectation of the exact beta disk
response under the normalized increment law. -/
theorem one_sub_integral_growingDensityOpenPinRadialReadout_eq_betaMarginal (k : ℕ) {n : ℕ}
    (z : ℂ) (r : Fin (n+1)) {δ : ℝ} (hδ : 0<δ) (hq : ‖z‖^2∈Icc 0 (1-δ))
    (hWide : 12≤δ*((k:ℝ)+2)) :
    let i : Site (k+2) (n+1) := (r,0)
    1-(∫ A,let v := pinnedRowCandidate A z i
      Real.exp (-((k:ℝ)+2)*growingDensityPinTilt z v i*growingDensityPinShare v i)
        ∂openMatrixLaw (k+2) (n+1))=
      ∫ y,growingDensityPinnedConditionalDiskResponse k r (‖z‖^2) y
        ∂growingDensityPinnedMarginalMeasure k r (‖z‖^2) := by
  intro i
  let μ := growingDensityPinnedMarginalMeasure k r (‖z‖^2)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_growingDensityPinnedMarginalMeasure k z r hδ hq hWide
  let R := growingDensityPinnedConditionalDiskResponse k r (‖z‖^2)
  let E (A : BandMatrix (k+2) (n+1)) := let v := pinnedRowCandidate A z i
    Real.exp (-((k:ℝ)+2)*growingDensityPinTilt z v i*growingDensityPinShare v i)
  have hE : Measurable E := by
    have h := (measurable_growingDensityPinRadialReadout z i).comp
      (measurable_pinnedRowCandidate_fixedParameter z i)
    simpa only [E,Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using h
  have hR : Measurable R := measurable_growingDensityPinnedConditionalDiskResponse k r hδ hq hWide
  have hBound (y : Fin n→ℝ) : R y∈Icc 0 1 :=
    growingDensityPinnedConditionalDiskResponse_mem_Icc k r hδ hq hWide y
  have hL : (∫ A,E A ∂openMatrixLaw (k+2) (n+1))=∫ y,1-R y ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hE.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ sub_nonneg.mpr (hBound y).2)
        (measurable_const.sub hR).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_growingDensityOpenPinRadialReadout_eq_betaMarginal k z r hδ hq hWide)
  have hRI : Integrable R μ := growingDensity_integrable_of_abs_bound μ hR
    (fun y ↦ by rw [abs_of_nonneg (hBound y).1]; exact (hBound y).2)
  change 1-(∫ A,E A ∂openMatrixLaw (k+2) (n+1))=∫ y,R y ∂μ
  rw [hL,integral_sub (integrable_const 1) hRI,integral_const,probReal_univ,one_smul,sub_sub_cancel]

end NHBandPoisson
