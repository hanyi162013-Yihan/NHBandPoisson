module

public import NHBandPoisson.GinibrePhysicalSchurGradeZero
public import NHBandPoisson.GaussianRowWeightStability
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! The two bounds for the true grade-zero integral approach the
flat Schur Gaussian uniformly over bounded microscopic sources. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

private def ginibreGradeZeroGaussianBound (b : ℕ) (p : ℝ×ℝ×ℝ) : ℝ :=
  let c := (1+p.1/2)*(1+p.2.1)
  Real.exp (-c*p.2.2-p.1/2)*(c⁻¹)^b

set_option maxHeartbeats 3500000 in
private theorem exists_ginibreGradeZeroGaussianBound_lipschitz
    (b : ℕ) (R : ℝ) :
    ∃ L : ℝ, 0<L ∧ ∀ {u v z : ℝ}, |u|≤1/2 → |v|≤1/2 → 0≤z → z≤R →
      |ginibreGradeZeroGaussianBound b (u,v,z)-Real.exp (-z)|≤L*(|u|+|v|) := by
  let K : ℝ := 8/3
  let A : ℝ := K*(b:ℝ)*K^(b-1)
  let E := Real.exp (1/4)
  let L := E*(A+|R|+1)
  have hK : 1≤K := by unfold K; norm_num
  have hA : 0≤A := by unfold A; positivity
  have hE : 0<E := Real.exp_pos _
  have hL : 0<L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro u v z hu hv hz hzR
  let c := (1+u/2)*(1+v)
  let a := -c*z-u/2
  let e := |u|+|v|
  have he : 0≤e := by unfold e; positivity
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  have hc : (3/8:ℝ)≤c := by
    unfold c
    have h₁ : (3/4:ℝ)≤1+u/2 := by linarith only [hu₁]
    have h₂ : (1/2:ℝ)≤1+v := by linarith only [hv₁]
    exact (by norm_num : (3/8:ℝ)=3/4*(1/2)).le.trans
      (mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁]))
  have hc₀ : 0<c := (by norm_num : (0:ℝ)<3/8).trans_le hc
  have hDiff : |c-1|≤e := by
    rw [show c-1=v+u/2*(1+v) by unfold c; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (by linarith only [hv₁] : 0≤1+v)]
    have h := mul_le_mul_of_nonneg_left (show 1+v≤3/2 by linarith only [hv₂])
      (div_nonneg (abs_nonneg u) (by norm_num : (0:ℝ)≤2))
    unfold e
    linarith only [h,abs_nonneg u]
  have hInv : c⁻¹≤K := by
    unfold K
    exact (inv_anti₀ (by norm_num) hc).trans_eq (by norm_num)
  have hInvDiff : |c⁻¹-1|≤K*e := by
    rw [show c⁻¹-1=(1-c)*c⁻¹ by field_simp [hc₀.ne'],
      abs_mul,abs_sub_comm,abs_of_nonneg (inv_nonneg.mpr hc₀.le),mul_comm K]
    exact mul_le_mul hDiff hInv (inv_nonneg.mpr hc₀.le) he
  have hPower : |c⁻¹^b-1|≤A*e := by
    have h := abs_pow_sub_pow_le (a:=c⁻¹) (b:=(1:ℝ)) (n:=b)
    rw [one_pow,abs_one,abs_of_nonneg (inv_nonneg.mpr hc₀.le)] at h
    refine h.trans ?_
    have hMax := (max_le hInv hK)
    calc
      _ ≤ (K*e)*(b:ℝ)*K^(b-1) := by
        gcongr
      _ = _ := by unfold A; ring
  have ha : a≤1/4 := by
    unfold a
    linarith only [mul_nonneg hc₀.le hz,hu₁]
  have hExp : |Real.exp a-Real.exp (-z)|≤E*((|R|+1)*e) := by
    rw [show Real.exp a-Real.exp (-z)=E*(Real.exp (a-1/4)-Real.exp (-z-1/4)) by
      unfold E
      rw [mul_sub,← Real.exp_add,← Real.exp_add]
      congr 2 <;> ring,abs_mul,abs_of_pos hE]
    apply mul_le_mul_of_nonneg_left _ hE.le
    have h := abs_exp_sub_exp_le_of_nonpos (sub_nonpos.mpr ha)
      (by linarith only [hz] : -z-1/4≤0)
    rw [sub_sub_sub_cancel_right] at h
    refine h.trans ?_
    rw [show a- -z= -((c-1)*z+u/2) by unfold a; ring,abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hz,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hZ := mul_le_mul hDiff (hzR.trans (le_abs_self R)) hz he
    unfold e at *
    nlinarith only [hZ,abs_nonneg u,abs_nonneg v]
  have hEq : ginibreGradeZeroGaussianBound b (u,v,z)-Real.exp (-z)=
      Real.exp a*(c⁻¹^b-1)+(Real.exp a-Real.exp (-z)) := by
    unfold ginibreGradeZeroGaussianBound a c
    dsimp only
    ring
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg a)]
  calc
    _ ≤ E*(A*e)+E*((|R|+1)*e) :=
      add_le_add (mul_le_mul (Real.exp_le_exp.mpr ha) hPower (abs_nonneg _) hE.le) hExp
    _ = _ := by unfold L; ring

set_option maxHeartbeats 3800000 in
theorem exists_ginibreRingPhysicalGradeZero_near_flat_rate (k : ℕ) (R : ℝ) :
    ∃ C L : ℝ, 0<C ∧ 0<L ∧ ∀ {l : ℕ}
      (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
      (a : ℂ) (z : Fin (k+1) → ℂ) {W : ℝ}, 0<W → ‖a‖≤1 →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      (k+1:ℝ)*ginibreFrameActualPrefixDeviation x≤1/128 →
      C*Real.sqrt (W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))≤1/2 →
      5*(24*(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2≤1/2 →
      let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
      z₀≤R →
      let Z := ginibreRingPhysicalGradeZeroIntegral a x z W
      Z≠⊤ ∧ |Z.toReal-Real.exp (-z₀)|≤L*(
        C*Real.sqrt (W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))+
          5*(24*(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2) := by
  obtain ⟨C,hC,HSandwich⟩ := exists_ginibreRingPhysicalGradeZero_sandwich k
  let b := Fintype.card (FlagLowerEntry (k+1))
  obtain ⟨L,hL,H⟩ := exists_ginibreGradeZeroGaussianBound_lipschitz b R
  refine ⟨C,L,hC,hL,?_⟩
  intro l x a z W hW ha hx hsmall hu hη z₀ hz₀ Z
  let u := C*Real.sqrt (W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))
  let η := 5*(24*(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2
  have hz : 0≤z₀ := by unfold z₀; positivity
  have hu₀ : 0≤u := by unfold u; positivity
  have hη₀ : 0≤η := by unfold η; positivity
  have hu' : u≤1/2 := hu
  have hη' : η≤1/2 := hη
  obtain ⟨hLow,hHigh⟩ := HSandwich x a z hW ha hx hsmall (hu'.trans_lt (by norm_num))
  have hUpper : Z≤ENNReal.ofReal (ginibreGradeZeroGaussianBound b (-u,-η,z₀)) := by
    convert hHigh using 1
    unfold ginibreGradeZeroGaussianBound
    dsimp only
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (mul_nonneg (by linarith only [hu']) (by linarith only [hη']))),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    simp only [neg_div,← sub_eq_add_neg,sub_neg_eq_add]
    rfl
  have hLower : ENNReal.ofReal (ginibreGradeZeroGaussianBound b (u,η,z₀))≤Z := by
    exact (by
      unfold ginibreGradeZeroGaussianBound
      dsimp only
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _),ENNReal.ofReal_pow (inv_nonneg.mpr (by positivity : 0≤(1+u/2)*(1+η)))]
      exact hLow)
  have hZ : Z≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
  have hUpper₀ : 0≤ginibreGradeZeroGaussianBound b (-u,-η,z₀) := by
    unfold ginibreGradeZeroGaussianBound
    dsimp only
    exact mul_nonneg (Real.exp_nonneg _)
      (pow_nonneg (inv_nonneg.mpr (mul_nonneg (by linarith only [hu']) (by linarith only [hη']))) _)
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper
  have hLowerReal := ENNReal.toReal_mono hZ hLower
  rw [ENNReal.toReal_ofReal hUpper₀] at hU
  have hLower₀ : 0≤ginibreGradeZeroGaussianBound b (u,η,z₀) := by
    unfold ginibreGradeZeroGaussianBound
    dsimp only
    positivity
  rw [ENNReal.toReal_ofReal hLower₀] at hLowerReal
  have hhU := (abs_le.mp (H (u:=-u) (v:=-η) (by simpa only [abs_neg,abs_of_nonneg hu₀] using hu)
    (by simpa only [abs_neg,abs_of_nonneg hη₀] using hη) hz hz₀)).2
  have hhL := (abs_le.mp (H (u:=u) (v:=η) (by simpa only [abs_of_nonneg hu₀] using hu)
    (by simpa only [abs_of_nonneg hη₀] using hη) hz hz₀)).1
  simp only [abs_neg,abs_of_nonneg hu₀,abs_of_nonneg hη₀] at hhU hhL
  change Z≠⊤ ∧ |Z.toReal-Real.exp (-z₀)|≤L*(u+η)
  exact ⟨hZ,abs_le.mpr ⟨by linarith only [hLowerReal,hhL],by linarith only [hU,hhU]⟩⟩

theorem exists_ginibreRingPhysicalGradeZero_near_flat (k : ℕ) {R ε : ℝ} (hε : 0<ε) :
    ∃ C d : ℝ, 0<C ∧ 0<d ∧ ∀ {l : ℕ}
      (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
      (a : ℂ) (z : Fin (k+1) → ℂ) {W : ℝ}, 0<W → ‖a‖≤1 →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/160) →
      (k+1:ℝ)*ginibreFrameActualPrefixDeviation x≤1/128 →
      C*Real.sqrt (W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x))≤d →
      5*(24*(k+1:ℝ)*ginibreFrameActualPrefixDeviation x)^2≤d →
      let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
      z₀≤R →
      let Z := ginibreRingPhysicalGradeZeroIntegral a x z W
      Z≠⊤ ∧ |Z.toReal-Real.exp (-z₀)|≤ε := by
  obtain ⟨C,L,hC,hL,H⟩ := exists_ginibreRingPhysicalGradeZero_near_flat_rate k R
  let d := min (ε/(2*L)) (1/2)
  have hd : 0<d := lt_min (div_pos hε (by positivity)) (by norm_num)
  refine ⟨C,d,hC,hd,?_⟩
  intro l x a z W hW ha hx hSmall hu hη z₀ hz₀ Z
  obtain ⟨hZ,hErr⟩ := H x a z hW ha hx hSmall (hu.trans (min_le_right _ _))
    (hη.trans (min_le_right _ _)) hz₀
  refine ⟨hZ,hErr.trans ?_⟩
  have h := (le_div_iff₀ (by positivity : 0<2*L)).mp (min_le_left (ε/(2*L)) (1/2))
  nlinarith only [h,mul_le_mul_of_nonneg_left hu hL.le,mul_le_mul_of_nonneg_left hη hL.le]

end NHBandPoisson
