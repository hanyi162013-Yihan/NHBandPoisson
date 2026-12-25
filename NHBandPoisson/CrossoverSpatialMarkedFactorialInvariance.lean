module

public import NHBandPoisson.CrossoverSpatialNormalizedMarkedCoarea
public import NHBandPoisson.CrossoverSpatialInterpolatedPinTests

/-! Spatial-source invariance of finite microscopic marked factorial
tests on bounded spectral windows. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "Z[" k "]" => F[k] → ℂ
local notation "Profile[" k "," l "]" => F[k] → J[l] → ℝ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "G[" k "," l "]" => X[k,l] × (FlagLowerEntry (k+1) → ℂ)

def crossoverSpatialOrderedRightProfileTest (k l p : ℕ) (a : J[l] → ℂ)
    (g : Z[k] × Profile[k,l] → ℝ≥0∞) : ℝ≥0∞ :=
  let W := (k+1)+p
  let c := crossoverSpatialMicroscopicScale l W
  let B (X : BandMatrix W (l+1)) := X + Matrix.diagonal (fun i : Site W (l+1) ↦ c*a i.1)
  ∫⁻ X : BandMatrix W (l+1), ∑ e : F[k] ↪ BandEigenvalueIndex W (l+1),
    g (c⁻¹ • (orderedEigenvalues (B X) ∘ e),
      fun j ↦ (l+1:ℝ) • markedBlockMass (orderedRightLine (B X) (e j))) ∂matrixLaw W (l+1)

theorem crossoverSpatialOrderedRightProfileTest_ne_top (k l p : ℕ) (a : J[l] → ℂ)
    (g : Z[k] × Profile[k,l] → ℝ≥0∞) {A : ℝ≥0∞} (hA : A ≠ ⊤) (hB : ∀ z, g z ≤ A) :
    crossoverSpatialOrderedRightProfileTest k l p a g ≠ ⊤ := by
  let W := (k+1)+p
  let E := F[k] ↪ BandEigenvalueIndex W (l+1)
  have h : crossoverSpatialOrderedRightProfileTest k l p a g ≤ ∫⁻ _ : BandMatrix W (l+1),
      (∑ _ : E, A) ∂matrixLaw W (l+1) :=
    lintegral_mono fun _ ↦ Finset.sum_le_sum (fun _ _ ↦ hB _)
  have hf : (∫⁻ _ : BandMatrix W (l+1), (∑ _ : E, A) ∂matrixLaw W (l+1)) ≠ ⊤ := by
    simp only [lintegral_const,measure_univ,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hA
  exact ne_top_of_le_ne_top hf h

theorem lintegral_spatialMicroscopicFactorialIntensity_eq_orderedRightProfileTest
    (k l p : ℕ) (a : J[l] → ℂ) (g : Z[k] → ℝ≥0∞) (hg : Measurable g) :
    let W := (k+1)+p
    let c := crossoverSpatialMicroscopicScale l W
    let B (X : BandMatrix W (l+1)) := X + Matrix.diagonal (fun i : Site W (l+1) ↦ c*a i.1)
    let s := Real.sqrt ((l+1:ℝ)*(W:ℝ))
    (∫⁻ z, g z ∂bandSpectralFactorialIntensity ((matrixLaw W (l+1)).map B) (k+1) s 0) =
      crossoverSpatialOrderedRightProfileTest k l p a (g ∘ Prod.fst) := by
  intro W c B s
  have hB : Measurable B := measurable_id.add_const _
  have hC : c⁻¹ = (s:ℂ) := by
    unfold c s crossoverSpatialMicroscopicScale
    simp only [Complex.ofReal_inv,inv_inv]
  have hF : Measurable (fun X : BandMatrix W (l+1) ↦ ∑ e : F[k] ↪ BandEigenvalueIndex W (l+1),
      g (fun i ↦ (s:ℂ)*(orderedEigenvalues X (e i)-0))) := by
    apply Finset.measurable_fun_sum
    intro e _
    apply hg.comp
    apply Measurable.of_eval
    intro i
    exact (measurable_scaledBandEigenvalues s 0).eval (a:=e i)
  rw [lintegral_bandSpectralFactorialIntensity _ _ _ hg,lintegral_map hF hB]
  unfold crossoverSpatialOrderedRightProfileTest
  apply lintegral_congr
  intro X
  apply Finset.sum_congr rfl
  intro e _
  change g (fun i ↦ (s:ℂ)*(orderedEigenvalues (B X) (e i)-0)) =
    g (c⁻¹ • (orderedEigenvalues (B X) ∘ e))
  rw [hC]
  simp only [sub_zero]
  rfl

private theorem abs_sub_toReal_lintegral_le_of_error {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f g e : Z → ℝ≥0∞) (he : Measurable e)
    (hf : (∫⁻ z, f z ∂μ) ≠ ⊤) (hg : (∫⁻ z, g z ∂μ) ≠ ⊤) (hE : (∫⁻ z, e z ∂μ) ≠ ⊤)
    (hfg : ∀ z, f z ≤ g z + e z) (hgf : ∀ z, g z ≤ f z + e z) :
    |(∫⁻ z, f z ∂μ).toReal - (∫⁻ z, g z ∂μ).toReal| ≤ (∫⁻ z, e z ∂μ).toReal := by
  have h₁ : (∫⁻ z, f z ∂μ) ≤ (∫⁻ z, g z ∂μ) + ∫⁻ z, e z ∂μ := by
    exact (lintegral_mono hfg).trans_eq (lintegral_add_right g he)
  have h₂ : (∫⁻ z, g z ∂μ) ≤ (∫⁻ z, f z ∂μ) + ∫⁻ z, e z ∂μ := by
    exact (lintegral_mono hgf).trans_eq (lintegral_add_right f he)
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg,hE⟩) h₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hE⟩) h₂
  rw [ENNReal.toReal_add hg hE] at h₁'
  rw [ENNReal.toReal_add hf hE] at h₂'
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem crossoverSpatialSpectralBounds_of_isBounded (k : ℕ) {E : Set Z[k]}
    (hE : Bornology.IsBounded E) (hMeas : MeasurableSet E) :
    ∃ B ≥ (0:ℝ), (∀ z ∈ E, ‖Matrix.diagonal z‖ ≤ B) ∧
      (∫⁻ z in E, ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)) ≠ ⊤ := by
  obtain ⟨r,hr⟩ := hE.subset_closedBall (0 : Z[k])
  let D := Metric.closedBall (0 : Z[k]) r
  have hD : IsCompact D := isCompact_closedBall _ _
  let v (z : Z[k]) := ‖(Matrix.vandermonde z).det‖^2
  have hDiag : Continuous (fun z : Z[k] ↦ Matrix.diagonal z) := continuous_id.matrix_diagonal
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn hDiag.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun z hz ↦ (hB z (hr hz)).trans (le_max_left _ _),?_⟩
  have hv₀ : Continuous (Matrix.vandermonde : Z[k] → Matrix F[k] F[k] ℂ) :=
    continuous_matrix fun i j ↦ (continuous_apply i).pow _
  have hv : Continuous v := hv₀.matrix_det.norm.pow 2
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn hv.continuousOn
  have he : (volume : Measure Z[k]) E ≠ ⊤ :=
    ne_top_of_le_ne_top hD.measure_lt_top.ne (measure_mono hr)
  have hLe : (∫⁻ z in E, ENNReal.ofReal (v z)) ≤ ∫⁻ _ : Z[k] in E, ENNReal.ofReal C := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hMeas] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC z (hr hz)))
  rw [lintegral_const,Measure.restrict_apply_univ] at hLe
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he) hLe

set_option maxHeartbeats 19000000 in
theorem eventually_crossoverSpatialOrderedRightProfileTest_abs_sub_le (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l p : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (E : Set Z[k]) (hE : MeasurableSet E)
    (hSpectral : ∀ z ∈ E, ‖Matrix.diagonal z‖ ≤ B)
    (hVol : (∫⁻ z in E, ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : J[l n] → ℂ) (g : Z[k] × Profile[k,l n] → ℝ≥0∞),
      (∀ i, ‖a i‖ ≤ K) → Measurable g → (∀ z, g z ≤ A) →
      (∀ ξ ∉ E, ∀ v, g (ξ,v) = 0) →
      |(crossoverSpatialOrderedRightProfileTest k (l n) (p n) a g).toReal -
        (crossoverSpatialOrderedRightProfileTest k (l n) (p n) 0 g).toReal| ≤ ε := by
  let W n := (k+1)+p n
  let V (z : Z[k]) := ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)
  let J₀ := ∫⁻ z in E, V z
  let Z₀ := (Real.pi^(k+1)*∏ j : F[k],(j.val.factorial:ℝ))⁻¹
  let e := ε/(Z₀*(J₀.toReal+1))
  have hZ₀ : 0 < Z₀ := by unfold Z₀; positivity
  have he : 0 < e := div_pos hε (mul_pos hZ₀ (by positivity))
  have hV : Measurable V := by
    have h : Continuous (Matrix.vandermonde : Z[k] → Matrix F[k] F[k] ℂ) :=
      continuous_matrix fun i j ↦ (continuous_apply i).pow _
    exact (h.matrix_det.norm.pow 2).measurable.ennreal_ofReal
  let Err (z : Z[k]) := ENNReal.ofReal (Z₀*e) * E.indicator V z
  have hErr : Measurable Err := (hV.indicator hE).const_mul _
  have hErrMass : (∫⁻ z, Err z) = ENNReal.ofReal (Z₀*e)*J₀ := by
    unfold Err J₀
    rw [lintegral_const_mul'' _ (hV.indicator hE).aemeasurable,lintegral_indicator hE]
  have hErrFin : (∫⁻ z, Err z) ≠ ⊤ := by
    rw [hErrMass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVol
  have hW₀ : ∀ n, 0 < W n := by intro n; unfold W; omega
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left (p n) (k+1)) hp
  have hMass := eventually_crossoverSpatialTrueTangentMass_ne_zero_ne_top k l W hγ hl hW hW₀ hRatio
  have hInt := eventually_integrable_crossoverSpatialPinCoordinateWeight_uniform k hγ hK hB l W hl hW hW₀ hRatio
  have hCmp := eventually_crossoverSpatialCalibratedDividedResponseTest_abs_sub_le k hγ hK hB l p hl hp hRatio hA he
  filter_upwards [hMass,hInt,hCmp,hp.eventually_ge_atTop 1,hl.eventually_ge_atTop 2]
    with n hn hI hC hp₀ hl₀ a g ha hg hgA hgE
  let N := W n*(l n+1)
  let m := N-(k+1)
  let Q := N-1
  let C := crossoverSpatialCenteredDividedPrefactor k (l n) (p n)
  let S := ENNReal.ofReal ((N:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1)))
  let f (ξ : Z[k]) (v : G[k,l n]) := g (ξ,crossoverSpatialMicroscopicRightProfile k (l n) v.1 ξ v.2)
  let T (a₀ : J[l n] → ℂ) (ξ : Z[k]) := crossoverSpatialDividedResponseTest k (l n) (W n) ξ a₀ (f ξ)
  let I (a₀ : J[l n] → ℂ) (ξ : Z[k]) := S * ENNReal.ofReal C * V ξ * T a₀ ξ
  have hN : 0 < N := Nat.mul_pos (hW₀ n) (Nat.succ_pos _)
  have hSize : (l n+1)*W n = Q+1 := by dsimp only [Q,N]; rw [Nat.mul_comm]; omega
  have hRank : (k+1)+m = Q+1 := by
    have hle : k+1 ≤ N := (Nat.le_add_right (k+1) (p n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold m Q
    omega
  have ha₀ (i : J[l n]) : ‖(0 : J[l n] → ℂ) i‖ ≤ K := by
    simpa only [Pi.zero_apply,norm_zero] using hK
  have hA₀ (a₀ : J[l n] → ℂ) (hA₁ : ∀ i, ‖a₀ i‖ ≤ K) :
      crossoverSpatialOrderedRightProfileTest k (l n) (p n) a₀ g = ∫⁻ ξ, I a₀ ξ := by
    have h := lintegral_ringShiftedOrderedRightProfiles_eq_normalizedSpatialResponse hSize hRank
      hp₀ (by omega) hn.1 hn.2 a₀ g hg E hgE (fun ξ hξ ↦ hI ξ a₀ (hSpectral ξ hξ) hA₁)
    have hN' : (l n+1:ℝ)*(W n:ℝ)=(N:ℝ) := by unfold N; push_cast; ring
    dsimp only at h
    rw [hN'] at h
    exact h
  have hIC (a₀ : J[l n] → ℂ) (hA₁ : ∀ i, ‖a₀ i‖ ≤ K) :
      (∫⁻ ξ, I a₀ ξ) ≠ ⊤ := hA₀ a₀ hA₁ ▸ crossoverSpatialOrderedRightProfileTest_ne_top k _ _ a₀ g hA hgA
  have hMeas (ξ : Z[k]) : Measurable (f ξ) := by
    have hr : Measurable (fun v : G[k,l n] ↦ crossoverSpatialMicroscopicRightProfile k (l n) v.1 ξ v.2) := by
      apply Measurable.of_eval
      intro j
      exact measurable_crossoverSpatialMicroscopicRightProfile k (l n) ξ j
    exact hg.comp (measurable_const.prodMk hr)
  have hI₀ (a₀ : J[l n] → ℂ) (hA₁ : ∀ i, ‖a₀ i‖ ≤ K) (ξ : Z[k]) (hξ : ξ ∈ E) :
      I a₀ ξ ≠ ⊤ := by
    have h := hI ξ a₀ (hSpectral ξ hξ) hA₁
    have hf : T a₀ ξ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hA
      ((hasFiniteIntegral_iff_norm _).mp h.2).ne)
      (crossoverSpatialDividedResponseTest_le_mass k (l n) (W n) ξ a₀ (f ξ) hA (fun _ ↦ hgA _))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hf
  have hRead (a₀ : J[l n] → ℂ) (ξ : Z[k]) :
      (I a₀ ξ).toReal = (V ξ).toReal*Z₀*
        crossoverSpatialCalibratedDividedResponseTest k (l n) (p n) ξ a₀ (f ξ) := by
    let D := ginibreMicroscopicDividedScale (k+1) N
    have hD : D ≠ 0 := (ginibreMicroscopicDividedScale_pos _ hN).ne'
    have h := inverse_power_mul_ginibreMicroscopicDividedScale (k+1) hN
    change (N:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1))*D = Z₀ at h
    unfold I
    have hC₀ : 0 ≤ C := crossoverSpatialCenteredDividedPrefactor_nonneg k _ _
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC₀]
    have hS : S.toReal = (N:ℝ)⁻¹^((k+1)+ginibreTriangularDimension (k+1)) :=
      ENNReal.toReal_ofReal (by positivity)
    change S.toReal*C*(V ξ).toReal*(T a₀ ξ).toReal = (V ξ).toReal*Z₀*(C/D*(T a₀ ξ).toReal)
    rw [hS,← h]
    field_simp [hD]
  have hDir (s t : J[l n] → ℂ) (hs : ∀ i, ‖s i‖ ≤ K) (ht : ∀ i, ‖t i‖ ≤ K)
      (hAbs : ∀ ξ ∈ E, |crossoverSpatialCalibratedDividedResponseTest k (l n) (p n) ξ s (f ξ) -
        crossoverSpatialCalibratedDividedResponseTest k (l n) (p n) ξ t (f ξ)| ≤ e) :
      ∀ ξ, I s ξ ≤ I t ξ + Err ξ := by
    intro ξ
    by_cases hξ : ξ ∈ E
    · have he₀ : Err ξ ≠ ⊤ := by unfold Err; simp [Set.indicator_of_mem hξ,ENNReal.mul_ne_top, V]
      apply (ENNReal.toReal_le_toReal (hI₀ s hs ξ hξ) (ENNReal.add_ne_top.mpr ⟨hI₀ t ht ξ hξ,he₀⟩)).mp
      rw [ENNReal.toReal_add (hI₀ t ht ξ hξ) he₀,hRead,hRead]
      have hE₁ : (Err ξ).toReal = Z₀*e*(V ξ).toReal := by
        simp [Err,Set.indicator_of_mem hξ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hZ₀.le he.le)]
      rw [hE₁]
      have hErr := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hAbs ξ hξ))
        (mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (V ξ).toReal) hZ₀.le)
      nlinarith only [hErr]
    · have hfs (v : G[k,l n]) : f ξ v = 0 := hgE ξ hξ _
      simp [I,T,crossoverSpatialDividedResponseTest,hfs]
  have hAbs (ξ : Z[k]) (hξ : ξ ∈ E) :=
    hC ξ a (f ξ) (hSpectral ξ hξ) ha (hMeas ξ) (fun _ ↦ hgA _)
  rw [hA₀ a ha,hA₀ 0 ha₀]
  refine (abs_sub_toReal_lintegral_le_of_error volume (I a) (I 0) Err hErr
    (hIC a ha) (hIC 0 ha₀) hErrFin
    (hDir a 0 ha ha₀ hAbs)
    (hDir 0 a ha₀ ha (fun ξ hξ ↦ by rw [abs_sub_comm]; exact hAbs ξ hξ))).trans ?_
  rw [hErrMass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hZ₀.le he.le)]
  calc
    _ ≤ Z₀*e*(J₀.toReal+1) := by gcongr; linarith
    _ = ε := by unfold e; field_simp [hZ₀.ne',show J₀.toReal+1 ≠ 0 by positivity]

theorem eventually_crossoverSpatialInterpolatedRightProfileTest_abs_sub_le (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l p : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (E : Set Z[k]) (hE : MeasurableSet E)
    (hSpectral : ∀ z ∈ E, ‖Matrix.diagonal z‖ ≤ B)
    (hVol : (∫⁻ z in E, ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : J[l n] → ℂ) (g : Z[k] × (F[k] → C(unitInterval,ℝ)) → ℝ≥0∞),
      (∀ i, ‖a i‖ ≤ K) → Measurable g → (∀ z, g z ≤ A) →
      (∀ ξ ∉ E, ∀ v, g (ξ,v) = 0) →
      let test (z : Z[k] × Profile[k,l n]) :=
        g (z.1,fun j ↦ crossoverSpatialInterpolateSiteMasses (l n) (z.2 j))
      |(crossoverSpatialOrderedRightProfileTest k (l n) (p n) a test).toReal -
        (crossoverSpatialOrderedRightProfileTest k (l n) (p n) 0 test).toReal| ≤ ε := by
  filter_upwards [eventually_crossoverSpatialOrderedRightProfileTest_abs_sub_le
    k hγ hK hB l p hl hp hRatio hA E hE hSpectral hVol hε] with n hn a g ha hg hgA hgE
  let test (z : Z[k] × Profile[k,l n]) :=
    g (z.1,fun j ↦ crossoverSpatialInterpolateSiteMasses (l n) (z.2 j))
  have hPath : Measurable (fun z : Z[k] × Profile[k,l n] ↦
      fun j ↦ crossoverSpatialInterpolateSiteMasses (l n) (z.2 j)) := by
    apply Measurable.of_eval
    intro j
    exact (continuous_crossoverSpatialInterpolateSiteMasses (l n)).measurable.comp
      ((measurable_pi_apply j).comp measurable_snd)
  exact hn a test ha (hg.comp (measurable_fst.prodMk hPath))
    (fun _ ↦ hgA _) (fun z hz _ ↦ hgE z hz _)

theorem eventually_spatialMicroscopicFactorialIntensity_abs_sub_le (k : ℕ)
    {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    (l p : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (E : Set Z[k]) (hE : MeasurableSet E) (hBounded : Bornology.IsBounded E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : J[l n] → ℂ) (g : Z[k] → ℝ≥0∞),
      (∀ i, ‖a i‖ ≤ K) → Measurable g → (∀ z, g z ≤ A) → (∀ ξ ∉ E, g ξ = 0) →
      let W := (k+1)+p n
      let c := crossoverSpatialMicroscopicScale (l n) W
      let B (X : BandMatrix W (l n+1)) := X + Matrix.diagonal (fun i : Site W (l n+1) ↦ c*a i.1)
      let s := Real.sqrt ((l n+1:ℝ)*(W:ℝ))
      |(∫⁻ z, g z ∂bandSpectralFactorialIntensity ((matrixLaw W (l n+1)).map B) (k+1) s 0).toReal -
        (∫⁻ z, g z ∂bandSpectralFactorialIntensity (matrixLaw W (l n+1)) (k+1) s 0).toReal| ≤ ε := by
  obtain ⟨B,hB,hDiag,hVol⟩ := crossoverSpatialSpectralBounds_of_isBounded k hBounded hE
  filter_upwards [eventually_crossoverSpatialOrderedRightProfileTest_abs_sub_le
    k hγ hK hB l p hl hp hRatio hA E hE hDiag hVol hε] with n hn a g ha hg hG hSupp
  have h₀ := lintegral_spatialMicroscopicFactorialIntensity_eq_orderedRightProfileTest k (l n) (p n) 0 g hg
  dsimp only at h₀
  have hb : (fun X : BandMatrix ((k+1)+p n) (l n+1) ↦ X +
      Matrix.diagonal (fun i : Site ((k+1)+p n) (l n+1) ↦ crossoverSpatialMicroscopicScale (l n) ((k+1)+p n) *
        (0 : J[l n] → ℂ) i.1)) = id := by
    funext X
    simp only [Pi.zero_apply,mul_zero,Matrix.diagonal_zero,add_zero,id_eq]
  rw [hb,Measure.map_id] at h₀
  dsimp only
  rw [lintegral_spatialMicroscopicFactorialIntensity_eq_orderedRightProfileTest k (l n) (p n) a g hg,h₀]
  exact hn a (g ∘ Prod.fst) ha (hg.comp measurable_fst) (fun z ↦ hG z.1) (fun ξ hξ _ ↦ hSupp ξ hξ)

end NHBandPoisson
