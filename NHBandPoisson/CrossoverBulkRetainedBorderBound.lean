module

public import NHBandPoisson.CrossoverBulkPhysicalBorderBound
public import NHBandPoisson.CrossoverBulkPhysicalRetainedSteps
public import NHBandPoisson.CrossoverBulkRetainedHeatCutoff
public import NHBandPoisson.GinibreRingScalarLocalRadii

/-! The determinant test is bounded on every fixed height and strict-source
tube of the shrinking retained chart, uniformly over all Haar anchors. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 7800000 in
theorem exists_eventually_crossoverBulkRetainedBorderDeterminant_source_bounds
    {δ τ K : ℝ} (hδ : 0<δ) (hτ : 0<τ) (hK : 1≤K)
    (l : ℕ→ℕ) (hl₃ : ∀ᶠ n in atTop,3≤l n+1)
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z : ℕ→F→ℂ) (hz : ∀ e>0,∀ᶠ n in atTop,∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤e)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {Ω : ℕ→Type*} (Z : ∀ n,Ω n→V[l n])
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Ω n ↦ u) (Z n) (b n)
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ n (p : Ω n) := crossoverCompactDecodedChartIncrements (Z n p)
    ∃ B d : ℝ,0<B ∧ 0<d ∧ ∀ᶠ n in atTop,∀ (u : G) (p : E n),p∈Cut n u →
      (∀ i,‖ginibreFramePhysicalPrefix (x n p.2.2) i‖≤K ∧ ‖(ginibreFramePhysicalPrefix (x n p.2.2) i)⁻¹‖≤K) →
      ∀ D T : M,‖D‖≤K → ‖T‖≤K →
        ‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n p.2.2)
          (ginibreClosedHeightReadout u (γ n p.2.1)) p.1 (W n) D T‖≤B ∧
        ∀ D' T' : M,‖D'‖≤K → ‖T'‖≤K → max ‖D'-D‖ ‖T'-T‖≤d →
          ‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n p.2.2)
            (ginibreClosedHeightReadout u (γ n p.2.1)) p.1 (W n) D' T'-
            crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n p.2.2)
              (ginibreClosedHeightReadout u (γ n p.2.1)) p.1 (W n) D T‖≤B*max ‖D'-D‖ ‖T'-T‖ := by
  intro E Cut x γ
  obtain ⟨r,B,d,hr,hB,hd,hBound⟩ :=
    exists_crossoverBulkPhysicalBorderDeterminant_source_bounds_on_regularChart k (A:=τ+1) hδ hK
  let C := ginibreRingScalarAngularConstant (k+1)
  have hC := ginibreRingScalarAngularConstant_nonneg (k+1)
  let ρ := min r 1/(2*(C+1))
  have hρ : 0<ρ := by unfold ρ; positivity
  let V₀ := 25+C*(2*(k+1:ℝ))
  have hV₀ : 0≤V₀ := by unfold V₀; positivity
  have hSmall : ∀ᶠ n in atTop,V₀*b n≤min r 1/2 := by
    have h := hb.const_mul V₀
    rw [mul_zero] at h
    exact h.eventually_le_const (half_pos (lt_min hr zero_lt_one))
  have hAngle : ∀ᶠ n in atTop,(Real.exp 1+2)*b n≤r := by
    have h := hb.const_mul (Real.exp 1+2)
    rw [mul_zero] at h
    exact h.eventually_le_const hr
  have hρ₁ : C*ρ≤min r 1/2 := by
    unfold ρ
    rw [mul_comm C,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<2*(C+1))).mpr
    have hM : 0≤min r 1 := (lt_min hr zero_lt_one).le
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : C≤C+1) hM).trans_eq
      (by ring)
  have hV₁ : 1≤V₀ := by
    unfold V₀
    linarith only [mul_nonneg hC (show 0≤2*(k+1:ℝ) by positivity)]
  refine ⟨B,d,hB,hd,?_⟩
  filter_upwards [hl₃,hRatio.eventually_le_const (lt_add_one τ),hz ρ hρ,
    hb.eventually_le_const (by norm_num : (0:ℝ)<1/8),hSmall,hAngle]
    with n hn hRn hZn hbn hSn hAn u p hp hFrame D T hD hT
  let F₀ := x n p.2.2
  let Y := ginibreClosedHeightReadout u (γ n p.2.1)
  let Ξ := ginibreCyclicCoordinateMatrix (Z n p.2.1)
  let g := ginibrePhysicalFrameBackward F₀
  let h := ginibrePhysicalFrameForward F₀
  have ha' : ‖a n‖≤1 := le_of_sq_le_sq (by linarith only [ha n,hδ]) zero_le_one
  obtain ⟨hClosed,hStep⟩ := crossoverBulkRetainedNormalizedChart_physical_steps
    (k:=k) (fun _ : Ω n ↦ u) (Z n) (hbn.trans (by norm_num)) hp
  have hΞ₀ (i : J[l n]) : ginibreMatrixOperatorNorm (Ξ i)≤(k+1:ℝ)*b n := by
    refine (ginibreMatrixOperatorNorm_le_rank_mul_l2Operator (Ξ i)).trans ?_
    have hR := (crossoverBulkPhysicalChartSize_bounds (k:=k)
      (ginibreFrameCloseCoordinates p.2.2) p.1 (crossoverCenterPhysicalAngularLog u (Z n p.2.1)) i).2.2.1.1
    have hX := hR.trans (hp.2 i)
    rw [norm_crossoverCenterPhysicalAngularLog_eq] at hX
    simpa only [Nat.cast_add,Nat.cast_one,Ξ] using
      (mul_le_mul_of_nonneg_left hX (by positivity : (0:ℝ)≤k+1))
  have hHerm (i : J[l n]) : (Ξ i).IsHermitian := isHermitian_ginibreCyclicCoordinateMatrix _ _
  have hY (i : J[l n]) :
      Y (finRotate (l n+1) i)=Y i*ginibreHermitianExponential (Ξ i) (hHerm i) := by
    have he : ginibreHermitianExponential (Ξ i) (hHerm i)=γ n p.2.1 i := Subtype.ext rfl
    rw [he]
    exact ginibreClosedHeightReadout_rotate u _ hClosed i
  have hGh (i : J[l n]) : ‖g i-1‖≤8*b n ∧ ‖h i-1‖≤4*b n := by
    have h := ginibreRingClosedFrame_local_size F₀ (fun j ↦ (hStep j).1.trans hbn) i
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_left (hStep _).1 (by norm_num)),
      h.2.trans (mul_le_mul_of_nonneg_left (hStep _).1 (by norm_num))⟩
  have hRadius (i : J[l n]) : ginibreRingScalarLocalRadius g h p.1 Ξ ρ i≤V₀*b n+C*ρ := by
    unfold ginibreRingScalarLocalRadius ginibreRingScalarFrameSize
    change _+C*(ginibreMatrixOperatorNorm (Ξ i)+ginibreMatrixOperatorNorm (Ξ ((finRotate (l n+1)).symm i))+ρ)≤_
    have h := mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add (hΞ₀ i) (hΞ₀ ((finRotate (l n+1)).symm i))) ρ) hC
    unfold V₀
    nlinarith only [h,(hGh i).1,(hGh i).2,(hGh (finRotate (l n+1) i)).1,
      (hGh (finRotate (l n+1) i)).2,(hStep i).2.1]
  have hRadius₀ i : ginibreRingScalarLocalRadius g h p.1 Ξ ρ i≤min r 1 :=
    (hRadius i).trans ((add_le_add hSn hρ₁).trans_eq (add_halves _))
  have hControls i := ginibreRingScalarLocalRadius_controls (Nat.succ_pos k) hn (a n) ha' (z n)
    (fun j ↦ (hZn j).1) hρ.le (fun j ↦ (hZn j).2) g h p.1 Ξ Y hHerm hY
    (fun j ↦ (hRadius₀ j).trans (min_le_right _ _)) i
  have hNeighbor i : ‖(Y (finRotate (l n+1) i)).val-(Y i).val‖≤r := by
    change ‖(ginibreClosedHeightReadout u (γ n p.2.1) (finRotate (l n+1) i)).val-
      (ginibreClosedHeightReadout u (γ n p.2.1) i).val‖≤r
    rw [norm_ginibreClosedHeightReadout_rotate_sub u _ hClosed i]
    exact (hStep i).2.2.trans hAn
  have hRel i j (hij : cyclicBlockDistance i j≤1) : ‖ginibreRingRelativeUnitary Y i j-1‖≤r := by
    rw [l2_norm_ginibreRingRelativeUnitary_sub_one]
    have hEq : ‖((Y i)⁻¹*Y j).val-(1:M)‖=‖(Y j).val-(Y i).val‖ := by
      rw [show ((Y i)⁻¹*Y j).val-(1:M)=((Y i)⁻¹).val*((Y j).val-(Y i).val) by
        rw [Matrix.mul_sub,show ((Y i)⁻¹).val*(Y i).val=1 from Unitary.star_mul_self_of_mem (Y i).property]
        rfl]
      exact CStarRing.norm_coe_unitary_mul (Y i)⁻¹ _
    rw [hEq]
    rcases ginibre_cyclicBlockDistance_le_one_cases i j hij with he|he|he
    · subst j
      simpa only [sub_self,norm_zero] using hr.le
    · subst j
      exact hNeighbor i
    · subst j
      rw [norm_sub_rev]
      simpa only [Equiv.apply_symm_apply] using hNeighbor ((finRotate (l n+1)).symm i)
  have hbr : b n≤r := ((le_mul_of_one_le_left (hb₀ n) hV₁).trans hSn).trans
    ((half_lt_self (lt_min hr zero_lt_one)).le.trans (min_le_left _ _))
  exact hBound hn (a n) (ha n) (z n) F₀ Y p.1 D T (hW n) hRn hD hT hFrame
    (fun i ↦ (hStep i).1.trans hbr)
    (fun i ↦ (hControls i).2.2.2.2.1.trans ((hRadius₀ i).trans (min_le_left _ _))) hRel

set_option maxHeartbeats 7800000 in
theorem exists_eventually_norm_crossoverBulkRetainedBorderDeterminant_le
    {δ τ K : ℝ} (hδ : 0<δ) (hτ : 0<τ) (hK : 1≤K)
    (l : ℕ→ℕ) (hl₃ : ∀ᶠ n in atTop,3≤l n+1)
    (a : ℕ→ℂ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (z : ℕ→F→ℂ) (hz : ∀ e>0,∀ᶠ n in atTop,∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤e)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {Ω : ℕ→Type*} (Z : ∀ n,Ω n→V[l n])
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Ω n ↦ u) (Z n) (b n)
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ n (p : Ω n) := crossoverCompactDecodedChartIncrements (Z n p)
    ∃ B>0,∀ᶠ n in atTop,∀ (u : G) (p : E n),p∈Cut n u →
      (∀ i,‖ginibreFramePhysicalPrefix (x n p.2.2) i‖≤K ∧ ‖(ginibreFramePhysicalPrefix (x n p.2.2) i)⁻¹‖≤K) →
      ∀ D T : M,‖D‖≤K → ‖T‖≤K →
        ‖crossoverBulkPhysicalBorderDeterminant (a n) (z n) (x n p.2.2)
          (ginibreClosedHeightReadout u (γ n p.2.1)) p.1 (W n) D T‖≤B := by
  intro E Cut x γ
  obtain ⟨B,d,hB,hd,h⟩ := exists_eventually_crossoverBulkRetainedBorderDeterminant_source_bounds
    hδ hτ hK l hl₃ a ha z hz W hW hRatio Z b hb₀ hb
  exact ⟨B,hB,h.mono fun n hn u p hp hFrame D T hD hT ↦ (hn u p hp hFrame D T hD hT).1⟩

end NHBandPoisson
