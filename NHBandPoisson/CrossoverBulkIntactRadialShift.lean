module

public import NHBandPoisson.CrossoverBulkIntactRadialPrefactor
public import NHBandPoisson.GinibreRadialShiftL2
public import NHBandPoisson.GinibreRingRadialTraceOffset
public import NHBandPoisson.GinibreRingAugmentedRadialChart

/-! Local estimates for the Wishart translation on intact angular pairs.
Its size is linear in the angular logarithms, while its real trace starts
at quadratic order in those logarithms. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 4800000 in
theorem exists_crossoverBulk_intactPair_radialShift_bounds (hk : 0<k) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ {l : ℕ},3≤l+1 →
      ∀ (a : ℂ) (z : F→ℂ) (Y : J[l]→U) (i : J[l]) (X Z : M)
        (hX : X.IsHermitian) (hZ : Z.IsHermitian),
      ‖a‖≤1 → (∀ j,‖z j‖≤1) → ∀ ρ : ℝ,0≤ρ → (∀ j,‖z j-a‖≤ρ) →
      ginibreRingAngularIncrement Y ((finRotate (l+1)).symm i)=ginibreHermitianExponential X hX →
      ginibreRingAngularIncrement Y i=ginibreHermitianExponential Z hZ →
      let r := max (ginibreMatrixOperatorNorm X) (ginibreMatrixOperatorNorm Z)
      r≤δ →
      let Ξ := ginibreRingRadialShift z Y i-‖a‖^2 • (1:M)
      IsUnit (ginibreRingAngularLower Y i).det ∧ ‖Ξ‖≤C*(r+ρ) ∧ |Ξ.trace.re|≤C*(r^2+ρ) := by
  obtain ⟨δ₀,K,hδ₀,hK,HInv⟩ := exists_norm_ginibreAngularInverse_sub_linear_le hk
  obtain ⟨δ₁,T,hδ₁,hT,HTrace⟩ := exists_abs_trace_re_bulkAngularInverse_sub_one_le hk
  let δ := min δ₀ (min δ₁ K⁻¹)
  let C := 2+(k:ℝ)*K+T+4*(k:ℝ)^5
  refine ⟨δ,C,lt_min hδ₀ (lt_min hδ₁ (inv_pos.mpr hK)),by unfold C; positivity,?_⟩
  intro l hL a z Y i X Z hX hZ ha hz ρ hρ hOff hPrev hHere r hr Ξ
  let _ : Nonempty F := ⟨⟨0,hk⟩⟩
  let Γ := ginibreRingRadialAngularFactor Y i
  have hΓ : Γ=ginibreOrdinaryAngularSiteMatrix X Z :=
    ginibreRingRadialAngularFactor_eq_exponential_of_pair hL Y i X Z hX hZ hPrev hHere
  have hr₀ : 0≤r := by
    open scoped Matrix.Norms.Operator in
      exact (norm_nonneg X).trans (le_max_left _ _)
  have h := HInv X Z r hr₀ (hr.trans (min_le_left _ _)) (le_max_left _ _) (le_max_right _ _)
  have hΓ₁ : IsUnit Γ.det := hΓ ▸ h.1
  have hΓ₂ : ginibreRadialEntryNorm (Γ⁻¹-1)≤K*r := by
    rw [hΓ]
    exact h.2.2
  have hrK : K*r≤1 := by
    exact (mul_le_mul_of_nonneg_left ((hr.trans (min_le_right _ _)).trans (min_le_right _ _)) hK.le).trans_eq
      (mul_inv_cancel₀ hK.ne')
  have hEntryOne : ginibreRadialEntryNorm (1:M)=1 := by
    open scoped Matrix.Norms.Elementwise in
      exact norm_one
  have hEntryTri : ginibreRadialEntryNorm Γ⁻¹≤ginibreRadialEntryNorm (Γ⁻¹-1)+ginibreRadialEntryNorm (1:M) := by
    open scoped Matrix.Norms.Elementwise in
      have hTri := norm_add_le (Γ⁻¹-1) (1:M)
      rw [sub_add_cancel] at hTri
      exact hTri
  have hΓ₃ : ginibreRadialEntryNorm Γ⁻¹≤2 :=
    hEntryTri.trans (by rw [hEntryOne]; linarith only [hΓ₂,hrK])
  have hΓ₄ : ‖Γ⁻¹-1‖≤(k:ℝ)*K*r := (l2_norm_le_ginibreRadialEntryNorm _).trans
    ((mul_le_mul_of_nonneg_left hΓ₂ (Nat.cast_nonneg _)).trans_eq (by ring))
  have hLower : IsUnit (ginibreRingAngularLower Y i).det := by
    change IsUnit (ginibreRingRadialAngularFactor Y i).det at hΓ₁
    rw [ginibreRingRadialAngularFactor,Matrix.det_mul] at hΓ₁
    exact isUnit_of_mul_isUnit_left hΓ₁
  refine ⟨hLower,?_,?_⟩
  · have hNorm := norm_ginibreRadialShift_sub_scalar_le_l2 z a Y i hΓ₁ hρ hz ha hOff hΓ₄
    have hR := mul_nonneg (show 0≤2+T+4*(k:ℝ)^5 by positivity) hr₀
    have hP := mul_nonneg (show 0≤(k:ℝ)*K+T+4*(k:ℝ)^5 by positivity) hρ
    exact hNorm.trans (by unfold C; nlinarith only [hR,hP])
  · have hTrace := norm_trace_ginibreRingRadialShift_sub_scalarAngular_le z a Y i hΓ₁ hΓ₃ hz ha hρ hOff
    have hAbs : |((Γ⁻¹-1).trace).re|≤T*r^2 := by
      rw [hΓ]
      exact (HTrace X Z hX hZ ((hr.trans (min_le_right _ _)).trans (min_le_left _ _))).2
    let A := (ginibreRingRadialShift z Y i).trace-((‖a‖^2:ℝ):ℂ)*Γ⁻¹.trace
    have hEq : Ξ.trace.re=A.re+‖a‖^2*(Γ⁻¹-1).trace.re := by
      unfold Ξ A
      simp only [Matrix.trace_sub,Matrix.trace_smul,Complex.real_smul,Matrix.trace_one,
        Fintype.card_fin,Complex.natCast_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      ring
    have ha' : ‖a‖^2≤1 := by nlinarith only [ha,norm_nonneg a,mul_nonneg (norm_nonneg a) (sub_nonneg.mpr ha)]
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖a‖)]
    have hA : |A.re|≤4*(k:ℝ)^5*ρ := (Complex.abs_re_le_norm _).trans hTrace
    have hB := ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hAbs)
    refine (add_le_add hA hB).trans ?_
    unfold C
    have hR := mul_nonneg (show 0≤2+(k:ℝ)*K+4*(k:ℝ)^5 by positivity) (sq_nonneg r)
    have hP := mul_nonneg (show 0≤2+(k:ℝ)*K+T by positivity) hρ
    nlinarith only [hR,hP]

end NHBandPoisson
