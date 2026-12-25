module

public import NHBandPoisson.CrossoverCenterSourceWeight
public import NHBandPoisson.GinibreRingAugmentedRadialChart

/-! The finite source clip has a uniform error on a sufficiently small
regular chart, with the same radius used for the continuum source. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology BoundedContinuousFunction

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

theorem norm_crossoverCenterAngularOrbitalAverage_le_l2 {k l : ℕ}
    (d : F[k]→ℂ) (Y : J[l]→G[k]) :
    ‖crossoverCenterAngularOrbitalAverage d Y‖≤(k+1:ℝ)*‖diagonal d‖^2 := by
  let D := diagonal d
  let c := (k+1:ℝ)*‖D‖^2
  let f (i : J[l]) := ((Y i).valᴴ*D*(Y i).val*Dᴴ).trace
  have hc (i : J[l]) : ‖f i‖≤c := by
    have h : ‖(Y i).valᴴ*D*(Y i).val‖=‖D‖ := by
      change ‖((Y i)⁻¹).val*D*(Y i).val‖=_
      rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
    let V := (Y i).valᴴ*D*(Y i).val*Dᴴ
    have hTrace : ‖V.trace‖≤(k+1:ℝ)*‖V‖ := by
      calc
        _ ≤ ∑ j,‖V j j‖ := norm_sum_le _ _
        _ ≤ ∑ _ : F[k],‖V‖ := Finset.sum_le_sum fun j _ ↦ norm_entry_le_ginibreL2OperatorNorm V j j
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    refine hTrace.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ‖(Y i).valᴴ*D*(Y i).val‖*‖Dᴴ‖ := norm_mul_le _ _
      _ = _ := by rw [h,Matrix.l2_opNorm_conjTranspose,pow_two]
  change ‖(∑ i,f i)/(l+1:ℂ)‖≤c
  rw [norm_div,show ‖(l+1:ℂ)‖=(l+1:ℝ) from by rw [← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
  apply (div_le_iff₀ (by positivity : 0<(l+1:ℝ))).mpr
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hc i).trans_eq (by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    ring))

theorem norm_crossoverComplexClip_sub_self {r : ℝ} (hr : 0<r) (z : ℂ) :
    ‖crossoverComplexClip r hr z-z‖=max 0 (‖z‖-r) := by
  by_cases hz : ‖z‖≤r
  · rw [crossoverComplexClip_eq_self_of_norm_le hr hz,sub_self,norm_zero,max_eq_left (sub_nonpos.mpr hz)]
  · have hz' := (lt_of_not_ge hz).le
    have hZ : 0<‖z‖ := hr.trans_le hz'
    change ‖(r/max r ‖z‖) • z-z‖=_
    rw [max_eq_right hz',show (r/‖z‖) • z-z=(-(1-r/‖z‖):ℝ) • z by
        rw [neg_sub,sub_smul,one_smul],norm_smul,norm_neg,Real.norm_of_nonneg
      (sub_nonneg.mpr ((div_le_one hZ).mpr hz')),sub_mul,one_mul,div_mul_cancel₀ _ hZ.ne',
      max_eq_right (sub_nonneg.mpr hz')]

theorem continuous_crossoverCenterSourceWeightRadius (k : ℕ) :
    Continuous (crossoverCenterSourceWeightRadius (k:=k)) := by
  have hD : Continuous (diagonal : (F[k]→ℂ)→M[k]) := by
    apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simpa only [diagonal_apply_eq] using (continuous_apply i : Continuous (fun a : F[k]→ℂ ↦ a i))
    · simp only [diagonal_apply_ne _ h]
      exact continuous_const
  exact Real.continuous_exp.comp ((hD.norm.pow 2).const_mul _)

set_option maxHeartbeats 4400000 in
theorem exists_norm_crossoverCenterFiniteSource_le_radius_add (k : ℕ)
    {D₀ ε : ℝ} (hε : 0<ε) :
    ∃ r>0,∃ N₀>0,∀ {l W : ℕ}, 3≤l+1 → 0<W → N₀≤(l+1:ℝ)*W →
      ∀ (d : F[k]→ℂ) (A : M[k]) (x : X[k,l]) (R : J[l]→M[k]) (Y : J[l]→G[k]),
        ‖diagonal d‖≤D₀ → (∀ i,‖R i-1‖≤r) →
        (∀ i,‖(Y (finRotate (l+1) i)).val-(Y i).val‖≤r) →
        ‖crossoverCenterOrdinaryAngularFactor d ((l+1:ℝ)*W) (W-(k+1)) R Y *
          (Real.exp (-crossoverSourcePositiveFiniteCost W A x):ℂ)‖≤
          crossoverCenterSourceWeightRadius d+ε := by
  obtain ⟨r,hr,N₀,hN₀,H⟩ :=
    exists_norm_crossoverCenterOrdinaryAngularFactor_sub_exp_le (k:=k+1) (D₀:=D₀) hε
  refine ⟨r,hr,N₀,hN₀,?_⟩
  intro l W hL hW hn d A x R Y hd hR hY
  let N := (l+1:ℝ)*W
  let M := W-(k+1)
  let δ := (M:ℝ)*((l+1:ℕ):ℝ)/N
  have hW₀ : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hW₁ : δ≤1 := by
    unfold δ N
    rw [Nat.cast_succ]
    refine (div_le_one (mul_pos (by positivity) hW₀)).mpr ?_
    exact mul_comm (M:ℝ) (l+1:ℝ) ▸
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have hδ : 0≤δ := by unfold δ N; positivity
  have hCompare := H hL hn (hW₁.trans (by norm_num : (1:ℝ)≤2)) d R Y
    ((ginibreRadialEntryNorm_le_l2 _).trans hd)
    (fun i ↦ (ginibreRadialEntryNorm_le_l2 _).trans (hR i))
    (fun i ↦ (ginibreRadialEntryNorm_le_l2 _).trans (hY i))
  let y := crossoverCenterOrdinaryAngularFactor d N M R Y
  let e := Complex.exp ((δ:ℂ)*crossoverCenterAngularOrbitalAverage d Y)
  have hExp : ‖e‖≤crossoverCenterSourceWeightRadius d := by
    unfold e crossoverCenterSourceWeightRadius
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (norm_crossoverCenterAngularOrbitalAverage_le_l2 d Y)) hδ).trans ?_
    exact mul_le_of_le_one_left (by positivity) hW₁
  have hBound : ‖y‖≤crossoverCenterSourceWeightRadius d+ε := by
    calc
      _ = ‖(y-e)+e‖ := congrArg norm (by ring)
      _ ≤ ‖y-e‖+‖e‖ := norm_add_le _ _
      _ ≤ ε+crossoverCenterSourceWeightRadius d := add_le_add hCompare hExp
      _ = _ := add_comm _ _
  have hRe : ‖(Real.exp (-crossoverSourcePositiveFiniteCost W A x):ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (crossoverSourcePositiveFiniteCost_nonneg hW₀.le A x))
  exact ((norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) hRe)).trans hBound

end NHBandPoisson
