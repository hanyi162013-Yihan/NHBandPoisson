module

public import NHBandPoisson.CrossoverBulkPositiveSectorEnvelope
public import NHBandPoisson.CrossoverPositiveMarkedQuarticVolume
public import NHBandPoisson.CrossoverSourcePositiveDefectProductRelativeMass

/-! Relative positive-sector mass with the tapered correction, a
retained Gaussian mark, and reserves for the strict and defective rows. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Filter Set WithLp ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "U[" k "," l "]" => (K[k] → RingIncrements (l+1))
local notation "Y[" k "," l "]" => (Fin l → HermitianMatrixCoordinates (k+1))
local notation "V[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1) × K[k])
local notation "loss[" k "]" => (12*(48*(k+1:ℝ))^2*8^4*(Fintype.card K[k]:ℝ))

set_option maxHeartbeats 9800000 in
theorem exists_crossoverBulkSourcePositive_marked_relative_envelope_with_retained (k : ℕ)
    {δ H S η : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hS : 0≤S) (hη : 0<η) :
    ∃ (ρ c : ℝ) (m : ℕ) (θ A B P b : ℝ), 0<ρ ∧ 0<c ∧ c≤1 ∧ 0<m ∧
      0<θ ∧ 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      (∀ n (u : U[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)=∅ →
        u∈ginibreFrameClippingBox η) ∧
      (∀ n (u : U[k,n]) i, i∉crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u) →
        ∀ p, |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField u i) p|≤η) ∧
      ∀ᶠ W : ℝ in atTop, ∀ n : ℕ, 3≤n+1 → ((n+1:ℕ):ℝ)/W≤H →
      ∀ (a : ℂ), ‖a‖^2≤1-δ → ∀ T : ℝ,0≤T → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ (D : Finset (Fin (n+1))) (M : V[k,n]→ℝ≥0∞),Measurable M →
      ∀ Q : ℝ≥0∞,Q≠0 → Q≠⊤ →
      let q := ‖a‖^2
      let E := insert (Fin.last n) D
      let μ := multivariateGaussian (0 : V[k,n]) ((2*W)⁻¹ • (crossoverPositiveDefectPrecision k q c E)⁻¹)
      let mask (x : V[k,n]) := toLp 2 (crossoverPositiveDefectZeroExtend E (fun i p ↦ x (i.val,p)))
      (∫⁻ x, (M (mask x))^4 ∂μ) ≤ Q^4 →
      let Z := ginibreFrameTangentFreePartition (k+1) n q W
      let d := Fintype.card K[k]
      ∃ g : Y[k,n]→ℝ≥0∞,
        Measurable g ∧
        (∫⁻ y,g y) ≤ Q*ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card)*Z ∧
        ∀ y,crossoverSourcePositiveDefectCollarSet ρ m y=D →
          ∀ C : M[k], C.trace=0 →
          (∃ t : ℝ,0≤t ∧ ‖(a • (1:M[k])+C).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*T^2) →
          let f := ginibreFrameCloseCoordinates y
          crossoverSourcePositiveTranslatedHaarWeight W a C y *
            ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost (crossoverSourcePositiveHaarChartBack y) C +
              (δ/64)*W*∑ i∈E,crossoverPositiveDefectSiteCost (f i))) *
            M (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (f i.val)))) ≤ g y := by
  let γ := δ/16
  have hγ : 0<γ := by unfold γ; positivity
  have hγ₁ : γ≤1 := by unfold γ; linarith only [hδ₁]
  obtain ⟨c,r,hc,hc₁,hr,HS⟩ := exists_crossoverBulkSourcePositiveTranslatedHaar_sector_envelope_with_retained k hδ hδ₁
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,HR⟩ :=
    exists_crossoverPositiveMarkedQuarticLikelihood_bound k hγ hγ₁ hc hc₁ (show 0≤loss[k] by positivity)
  let ε := min η (min r ε₀)
  have hε : 0<ε := lt_min hη (lt_min hr hε₀)
  have hεr : ε≤r := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀' : ε≤ε₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,HC,HRet,HE⟩ := HS ε hε hεr
  obtain ⟨A,B,P,hA,hB,hP,HP⟩ :=
    exists_crossoverPositiveDefectSector_product_relative_bounds k hγ hγ₁ hH hc hc₁ hC
  let L := 16*S*((k+1:ℝ)*(2+2*ε/3))
  refine ⟨ρ,c,m,θ,Real.exp L*A,B,P,b,hρ,hc,hc₁,hm,hθ,mul_pos (Real.exp_pos _) hA,hB,hP,hb,?_,?_,?_⟩
  · intro n u h i p
    exact (HC n u h i p).trans (min_le_left _ _)
  · intro n u i hi p
    exact (HRet n u i hi p).trans (min_le_left _ _)
  filter_upwards [HP,eventually_ge_atTop W₀] with W hProd hWidth n hn hRatio a hBulk T hT hSmall hSize
  intro D M hM Q hQ₀ hQ₁ q E μ mask hMoment Z d
  have hW : 0<W := hW₀.trans_le hWidth
  have hq : 0≤q := sq_nonneg _
  have hBulkγ : q≤1-γ := by unfold q γ; linarith only [hBulk,hδ]
  let F := crossoverPositiveDefectBadWeight (k:=k) D γ W
  let G := crossoverSourcePositiveDefectRetainedShiftWeight (k:=k) D q c ε W loss[k]
  let m₀ (y : {i : Fin (n+1) // i∉E}→HermitianMatrixCoordinates (k+1)) :=
    M (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (y i))))
  let M₁ := ∫⁻ y,G y*m₀ y
  let K := ENNReal.ofReal (Real.exp (W*(16*T^2*((n+1:ℝ)*(k+1:ℝ)*(2+2*ε/3)))-b*W*D.card))
  let g (y : Y[k,n]) := K*F (crossoverPinnedPositiveDefectSplit D y).1*
    (G (crossoverPinnedPositiveDefectSplit D y).2*m₀ (crossoverPinnedPositiveDefectSplit D y).2)
  have hm₀ : Measurable m₀ := hM.comp ((PiLp.continuous_toLp 2 (fun _ : Fin (n+1)×K[k] ↦ ℝ)).measurable.comp
    ((measurable_crossoverPositiveDefectZeroExtend E).comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun p ↦ (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.measurable.comp
        (measurable_pi_apply i))))
  have hF : Measurable F := measurable_crossoverPositiveDefectBadWeight D γ W
  have hG : Measurable G := measurable_crossoverSourcePositiveDefectRetainedShiftWeight D q c ε W loss[k]
  have hMeas : Measurable (crossoverPinnedPositiveDefectSplit (k:=k) D) :=
    (crossoverPinnedPositiveDefectSplit (k:=k) D).measurable
  have hFixed (i : Fin (n+1)) : (finRotate (n+1)).symm i≠i := fun h ↦
    finRotate_ne_self hn i (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n+1)) h |>.symm)
  have hMask : Measurable (fun x : V[k,n] ↦ M (mask x)) := hM.comp (
    (PiLp.continuous_toLp 2 (fun _ : Fin (n+1)×K[k] ↦ ℝ)).measurable.comp
      ((measurable_crossoverPositiveDefectZeroExtend E).comp (measurable_pi_iff.mpr fun i ↦
        measurable_pi_iff.mpr fun p ↦ ((measurable_pi_apply (i.val,p)).comp (PiLp.continuous_ofLp 2 _).measurable))))
  have hGaussian := HR (finRotate (n+1)) hFixed hq hBulkγ hWidth hε hε₀' E
    (crossoverPositiveRegularEdges E) (fun x ↦ M (mask x)) hMask hMoment
  have hQpow : (Q^4)^(1/4:ℝ)=Q := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  dsimp only at hGaussian
  rw [hQpow] at hGaussian
  have hComplete := lintegral_crossoverSourcePositiveDefectRetainedShiftWeight_completed_marked_le
    k n D q c ε hW (show 0≤loss[k] by positivity) M hM
  dsimp only at hComplete
  let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
  let L₀ := ginibreFrobeniusCoordinateVolumeFactor (k+1)
  let j := Fintype.card {i : Fin (n+1) // i∉E}
  let Y₀ := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W)))
  let Z₀ := ∫⁻ x : Fin (n+1)×K[k]→ℝ,
    ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ crossoverPositiveDefectPrecision k q c E *ᵥ x)))
  have hAbsolute : V^E.card*(L₀^j*M₁) ≤ (Y₀*Q)*Z₀ := by
    have h := hComplete.trans hGaussian
    rwa [Nat.mul_comm E.card d,pow_mul] at h
  have hDivide : V^E.card*(L₀^j*(M₁/Q)) ≤ Y₀*Z₀ := by
    have h := ENNReal.div_le_of_le_mul (show V^E.card*(L₀^j*M₁)≤Y₀*Z₀*Q by
      exact hAbsolute.trans_eq (by ac_rfl))
    simpa only [div_eq_mul_inv,mul_assoc] using h
  have hRelative := hProd n hn hRatio hq hBulkγ D (M₁/Q) hDivide
  let R₀ := ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*P^D.card)
  have hProduct : (∫⁻ y,F y)*M₁ ≤ Q*R₀*Z := by
    have h : (∫⁻ y,F y)*(M₁/Q)≤R₀*Z := hRelative
    calc
      _ = Q*((∫⁻ y,F y)*(M₁/Q)) := by
        rw [div_eq_mul_inv]
        calc
          _ = (Q*Q⁻¹)*((∫⁻ y,F y)*M₁) := by
            rw [ENNReal.mul_inv_cancel hQ₀ hQ₁,one_mul]
          _ = _ := by ac_rfl
      _ ≤ Q*(R₀*Z) := mul_le_mul' le_rfl h
      _ = _ := by rw [mul_assoc]
  refine ⟨g,(measurable_const.mul (hF.comp (measurable_fst.comp hMeas))).mul
    ((hG.mul hm₀).comp (measurable_snd.comp hMeas)),?_,?_⟩
  · have h := lintegral_crossoverPinnedPositiveDefectSplit_le D g K F (fun y ↦ G y*m₀ y)
      hF (hG.mul hm₀) (fun _ ↦ le_rfl)
    refine h.trans ?_
    change K*(∫⁻ y,F y)*M₁ ≤ _
    rw [mul_assoc]
    have hCorrection : W*(16*T^2*((n+1:ℝ)*(k+1:ℝ)*(2+2*ε/3)))≤L := by
      have h := mul_le_mul_of_nonneg_right hSize (show 0≤16*((k+1:ℝ)*(2+2*ε/3)) by positivity)
      unfold L
      nlinarith only [h]
    have hExp : K≤ENNReal.ofReal (Real.exp (L-b*W*D.card)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right hCorrection _))
    refine (mul_le_mul' hExp hProduct).trans_eq ?_
    rw [show ENNReal.ofReal (Real.exp (L-b*W*D.card))*(Q*R₀*Z)=
      Q*(ENNReal.ofReal (Real.exp (L-b*W*D.card))*R₀)*Z by ac_rfl]
    congr 2
    unfold R₀
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),sub_eq_add_neg,Real.exp_add,
      show -(b*W*(D.card:ℝ))=(D.card:ℝ)*(-b*W) by ring,Real.exp_nat_mul,mul_pow]
    congr 1
    ring
  · intro y hy A₀ hA₀ hDet f
    have h := HE n a A₀ hA₀ hBulk hT hDet hSmall hW.le D y hy
    dsimp only at h
    have hMark : M (toLp 2 (crossoverPositiveDefectZeroExtend E
        (fun i ↦ ginibreHermitianTangentComponent (f i.val)))) = m₀ ((crossoverPinnedPositiveDefectSplit D y).2) := by
      unfold m₀
      have hGood (i : {i : Fin (n+1) // i∉E}) :
          ((crossoverPinnedPositiveDefectSplit D y).2 i)=f i.val :=
        crossoverPinnedPositiveDefectSplit_closed_good D y i
      simp_rw [hGood]
    rw [hMark]
    exact (mul_le_mul' h le_rfl).trans_eq (by unfold g K F G; ac_rfl)

theorem exists_crossoverBulkSourcePositive_marked_relative_envelope (k : ℕ)
    {δ H S η : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (hS : 0≤S) (hη : 0<η) :
    ∃ (ρ c : ℝ) (m : ℕ) (θ A B P b : ℝ), 0<ρ ∧ 0<c ∧ c≤1 ∧ 0<m ∧
      0<θ ∧ 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      (∀ n (u : U[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)=∅ →
        u∈ginibreFrameClippingBox η) ∧
      ∀ᶠ W : ℝ in atTop, ∀ n : ℕ, 3≤n+1 → ((n+1:ℕ):ℝ)/W≤H →
      ∀ (a : ℂ), ‖a‖^2≤1-δ → ∀ T : ℝ,0≤T → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ (D : Finset (Fin (n+1))) (M : V[k,n]→ℝ≥0∞),Measurable M →
      ∀ Q : ℝ≥0∞,Q≠0 → Q≠⊤ →
      let q := ‖a‖^2
      let E := insert (Fin.last n) D
      let μ := multivariateGaussian (0 : V[k,n]) ((2*W)⁻¹ • (crossoverPositiveDefectPrecision k q c E)⁻¹)
      let mask (x : V[k,n]) := toLp 2 (crossoverPositiveDefectZeroExtend E (fun i p ↦ x (i.val,p)))
      (∫⁻ x, (M (mask x))^4 ∂μ) ≤ Q^4 →
      let Z := ginibreFrameTangentFreePartition (k+1) n q W
      let d := Fintype.card K[k]
      ∃ g : Y[k,n]→ℝ≥0∞,
        Measurable g ∧
        (∫⁻ y,g y) ≤ Q*ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card)*Z ∧
        ∀ y,crossoverSourcePositiveDefectCollarSet ρ m y=D →
          ∀ C : M[k], C.trace=0 →
          (∃ t : ℝ,0≤t ∧ ‖(a • (1:M[k])+C).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*T^2) →
          let f := ginibreFrameCloseCoordinates y
          crossoverSourcePositiveTranslatedHaarWeight W a C y *
            ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost (crossoverSourcePositiveHaarChartBack y) C +
              (δ/64)*W*∑ i∈E,crossoverPositiveDefectSiteCost (f i))) *
            M (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (f i.val)))) ≤ g y := by
  obtain ⟨ρ,c,m,θ,A,B,P,b,hρ,hc,hc₁,hm,hθ,hA,hB,hP,hb,hChart,_,HB⟩ :=
    exists_crossoverBulkSourcePositive_marked_relative_envelope_with_retained k hδ hδ₁ hH hS hη
  exact ⟨ρ,c,m,θ,A,B,P,b,hρ,hc,hc₁,hm,hθ,hA,hB,hP,hb,hChart,HB⟩

end NHBandPoisson
