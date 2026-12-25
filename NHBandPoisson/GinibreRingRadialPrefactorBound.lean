module

public import NHBandPoisson.GinibreRingRadialTraceOffset

/-! The prefactor of the radial replacement retains the Gaussian angular penalty. -/

@[expose] public noncomputable section

open Matrix Filter Set
open scoped BigOperators ENNReal Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

def ginibreRingAngularChart (δ : ℝ) : Set (J → U) :=
  {Y | ∀ i, ‖((Y ((finRotate (l+1)).symm i))⁻¹*Y i).val-(1:M)‖ ≤ δ ∧
    ‖((Y (finRotate (l+1) i))⁻¹*Y i).val-(1:M)‖ ≤ δ}

theorem ginibreRingAngularChart_mono {δ ε : ℝ} (h : δ ≤ ε) :
    ginibreRingAngularChart (k:=k) (l:=l) δ ⊆ ginibreRingAngularChart ε := by
  intro Y hY i
  exact ⟨(hY i).1.trans h,(hY i).2.trans h⟩

private theorem exists_norm_det_ginibreNearIdentity_ge :
    ∃ δ > 0, ∀ A : M, ‖A-(1:M)‖ ≤ δ → (1:ℝ)/2 ≤ ‖A.det‖ := by
  have hD : Continuous (fun A : M ↦ ‖A.det‖) := continuous_id.matrix_det.norm
  have h : ∀ᶠ A : M in 𝓝 (1:M), (1:ℝ)/2 < ‖A.det‖ :=
    continuousAt_const.eventually_lt hD.continuousAt (by simp; norm_num)
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,by positivity,fun A hA ↦ (hR ?_).le⟩
  rw [dist_eq_norm]
  linarith

theorem exists_ginibreRingAngularChart_log_le {qMax : ℝ} (hqMax : qMax < 1) :
    ∃ δ > 0, ∃ c > 0, ∀ (l : ℕ), 3 ≤ l+1 →
      ∀ Y : Fin (l+1) → U, Y ∈ ginibreRingAngularChart δ →
      ∀ (q : ℝ), 0 ≤ q → q ≤ qMax → ∀ i,
      let Γ := ginibreRingRadialAngularFactor Y i
      IsUnit Γ.det ∧ ‖Γ⁻¹‖ ≤ 2 ∧ 1/2 ≤ ‖Γ.det‖ ∧
        Real.log ‖Γ.det‖+q*(Γ⁻¹-(1:M)).trace.re ≤ -c*ginibreRingAngularGap Y i := by
  obtain ⟨r,hr,c,hc,hLog⟩ := exists_ginibreLocalAngularLog_le (k:=k) hqMax
  obtain ⟨t,ht,hInv⟩ := exists_ginibreInverse_near_one (k:=k) zero_lt_one
  obtain ⟨s,hs,hDet⟩ := exists_norm_det_ginibreNearIdentity_ge (k:=k)
  let δ := min r (min t s)
  have hδ : 0 < δ := lt_min hr (lt_min ht hs)
  refine ⟨δ,hδ,c,hc,?_⟩
  intro l hL Y hY q hq hq' i Γ
  let A := (Y ((finRotate (l+1)).symm i))⁻¹*Y i
  let B := (Y (finRotate (l+1) i))⁻¹*Y i
  have hAB : Γ-(1:M) = ginibreLocalAngularDeviation A B := ginibreRingRadialAngularFactor_sub_one_eq hL Y i
  have hΓ : Γ=(1:M)+ginibreLocalAngularDeviation A B := by rw [← hAB]; abel
  have hBound : ‖Γ-(1:M)‖ ≤ δ := by
    rw [hAB]
    exact norm_ginibreLocalAngularDeviation_le A B hδ.le (hY i).1 (hY i).2
  have hN := (hInv Γ (hBound.trans ((min_le_right _ _).trans (min_le_left _ _)))).2
  have hΓN : ‖Γ⁻¹‖ ≤ 2 := by
    rw [show Γ⁻¹=Γ⁻¹-(1:M)+1 by abel]
    apply (norm_add_le _ _).trans
    have hOne : ‖(1:M)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
      by_cases h : i=j <;> simp [Matrix.one_apply,h]
    exact (add_le_add hN.le hOne).trans_eq (by norm_num)
  obtain ⟨hU,h⟩ := hLog A B ((hY i).1.trans (min_le_left _ _))
    ((hY i).2.trans (min_le_left _ _)) q hq hq'
  rw [← hΓ] at hU h
  exact ⟨hU,hΓN,hDet Γ (hBound.trans ((min_le_right _ _).trans (min_le_right _ _))),h⟩

theorem norm_ginibreRingRadialReplacementPrefactor_le
    (n : ℕ) (z : F → ℂ) (Y : J → U) (a : ℂ) {c ρ : ℝ}
    (hρ : 0 ≤ ρ) (ha : ‖a‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1) (hOffset : ∀ i, ‖z i-a‖ ≤ ρ)
    (hControl : ∀ i : J,
      let Γ := ginibreRingRadialAngularFactor Y i
      IsUnit Γ.det ∧ ‖Γ⁻¹‖ ≤ 2 ∧ 1/2 ≤ ‖Γ.det‖ ∧
        Real.log ‖Γ.det‖+‖a‖^2*(Γ⁻¹-(1:M)).trace.re ≤ -c*ginibreRingAngularGap Y i) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    ‖ginibreRingRadialReplacementPrefactor w n z Y‖ ≤
      (ginibreWishartTiltMass w k n).toReal^(l+1) *
        Real.exp (((l+1:ℕ):ℝ)*(w*((k:ℝ)*‖a‖^2+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2)-
          c*w*(∑ i, ginibreRingAngularGap Y i)) := by
  intro w
  let Γ := ginibreRingRadialAngularFactor Y
  let Ξ := ginibreRingRadialShift z Y
  let q := ‖a‖^2
  let M₀ := (ginibreWishartTiltMass w k n).toReal
  let B := w*((k:ℝ)*q+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2
  have hw : 0 ≤ w := by positivity
  have hM₀ : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have hSite (i : J) : ‖(Γ i).det‖^n*Real.exp (w*(Ξ i).trace.re) ≤
      Real.exp (B-c*w*ginibreRingAngularGap Y i) := by
    obtain ⟨hU,hN,hD,hLog⟩ := hControl i
    change IsUnit (Γ i).det at hU
    change (1:ℝ)/2 ≤ ‖(Γ i).det‖ at hD
    change Real.log ‖(Γ i).det‖+q*((Γ i)⁻¹-(1:M)).trace.re ≤
      -c*ginibreRingAngularGap Y i at hLog
    have hTr := trace_re_ginibreRingRadialShift_le z a Y i hU hN hz ha hρ hOffset
    change (Ξ i).trace.re ≤ q*((Γ i)⁻¹).trace.re+4*(k:ℝ)^5*ρ at hTr
    have hPos : 0 < ‖(Γ i).det‖ := (by norm_num : (0:ℝ)<1/2).trans_le hD
    have hLower := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hD
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hLower
    have hTr₁ : (((Γ i)⁻¹-(1:M)).trace).re=((Γ i)⁻¹).trace.re-(k:ℝ) := by
      simp only [Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,Complex.sub_re,Complex.natCast_re]
    rw [hTr₁] at hLog
    have hLog' := mul_le_mul_of_nonneg_left hLog hw
    have hLower' := mul_le_mul_of_nonneg_left hLower (by positivity : 0 ≤ (k:ℝ))
    have hTr' := mul_le_mul_of_nonneg_left hTr hw
    rw [← Real.exp_log hPos,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hW : w=(k:ℝ)+(n:ℝ) := by simp [w]
    dsimp only [B]
    nlinarith only [hW,hLog',hLower',hTr',
      congrArg (fun x : ℝ ↦ x*Real.log ‖(Γ i).det‖) hW]
  have hs (i : J) : ‖Complex.exp ((w:ℂ)*(Ξ i).trace)‖ = Real.exp (w*(Ξ i).trace.re) := by
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold ginibreRingRadialReplacementPrefactor
  simp only [norm_mul,norm_prod,norm_pow,Complex.norm_real]
  change (∏ i : J, ‖(Γ i).det‖^n)*(∏ i : J, ‖M₀‖*‖Complex.exp ((w:ℂ)*(Ξ i).trace)‖) ≤ _
  simp only [Real.norm_of_nonneg hM₀,hs]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_left_comm,← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ M₀^(l+1))
  calc
    _ ≤ ∏ i : J, Real.exp (B-c*w*ginibreRingAngularGap Y i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hSite i)
    _ = _ := by
      rw [← Real.exp_sum,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end NHBandPoisson
