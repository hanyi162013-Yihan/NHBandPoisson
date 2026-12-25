module

public import NHBandPoisson.CrossoverPinnedRelativeFrame
public import NHBandPoisson.CrossoverBulkResidualTrace
public import NHBandPoisson.CrossoverPhysicalSpatialScaleInvariance
public import NHBandPoisson.CrossoverSpatialRegularResidual

/-! The actual microscopic source has small lag traces when the
relative positive and unitary frames vary little at that lag. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Kronecker Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => Matrix (J×F) F ℂ

set_option maxHeartbeats 5000000 in
theorem norm_ginibrePhysicalPinned_tracePair_le_frameOscillation
    (hL : 3≤l+1) (Q : V) (T D : M) (ε : ℝ) (u : J→U) (i j : J)
    (hT : T.trace=0) (hD : D.trace=0)
    {K α β γ : ℝ} (hK : 0≤K) (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ)
    (hFrame : ∀ s,‖ginibreRingBlockRows Q s‖≤K ∧ ‖(ginibreRingBlockRows Q s)⁻¹‖≤K)
    (hUnit : IsUnit (ginibreRingBlockRows Q j).det)
    (hClose : ‖ginibreRingBlockRows Q i-ginibreRingBlockRows Q j‖≤α)
    (hAngle : ‖(u i).val-(u j).val‖≤β)
    (hStep : ∀ t,ginibreRingOrdinaryWeight i t≠0 → ‖ginibreRingBlockRows Q t-ginibreRingBlockRows Q i‖≤γ) :
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    let C := (∑ s,ginibreRingOrdinaryWeight i s • G s : M)
    IsUnit C.det → ‖C⁻¹‖≤K →
    let X := ginibreRingResidualBySite Q T D ε*ginibreRingCutAmplitudeTransfer Q
    let e := ginibreRingAugmentedTensorEquiv l (k+1)
    let E := (crossoverPhysicalGaugedResidual u X).submatrix e e
    let c := ((k+1:ℝ)^2)*(K^2* |ε| *‖D‖*β + ‖T‖*(4*K^4*γ+K*α))
    ‖(ginibreSiteEdgeBlock E (.inl i) (.inr j)).trace‖≤c ∧
      ‖(ginibreSiteEdgeBlock E (.inr j) (.inl i)).trace‖≤c := by
  intro G C hC hCi X e E c
  let H s := ginibreRingBlockRows Q s
  let K₀ := (H j)⁻¹*H i
  have hK₀ : ‖K₀‖≤K^2 := by
    unfold K₀
    exact (norm_mul_le _ _).trans ((mul_le_mul (hFrame j).2 (hFrame i).1 (norm_nonneg _) hK).trans_eq
      (pow_two K).symm)
  have hTrace : ‖K₀.trace‖≤(k+1:ℝ)*K^2 := by
    calc
      _ ≤ ∑ i : F,‖K₀ i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : F,K^2 := Finset.sum_le_sum fun i _ ↦ (norm_entry_le_ginibreL2OperatorNorm _ i i).trans hK₀
      _ = _ := by simp [nsmul_eq_mul]
  have hK₁ : ‖K₀-1‖≤K*α :=
    (norm_ginibrePinnedRelativeHeight_sub_one_le (H i) (H j) hUnit).trans
      (mul_le_mul (hFrame j).2 hClose (norm_nonneg _) hK)
  have hG (t : J) (ht : ginibreRingOrdinaryWeight i t≠0) : ‖G t-G i‖≤2*K*γ := by
    change ‖(H t)ᴴ*H t-(H i)ᴴ*H i‖≤_
    rw [show (H t)ᴴ*H t-(H i)ᴴ*H i=((H t)ᴴ-(H i)ᴴ)*H t+(H i)ᴴ*(H t-H i) by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
    refine (add_le_add
      (mul_le_mul (hStep t ht) (hFrame t).1 (norm_nonneg _) hγ)
      (mul_le_mul (hFrame i).1 (hStep t ht) (norm_nonneg _) hK)).trans_eq ?_
    ring
  have hC' : ‖C-G i‖≤2*K*γ :=
    norm_ginibreRingWeightedGram_sub_le hL G i i (by positivity) hG
  have hNear (t : J) (ht : ginibreRingOrdinaryWeight i t≠0) : ‖C⁻¹*G t*K₀-1‖≤4*K^4*γ+K*α := by
    have hDiff : ‖G t-C‖≤4*K*γ := by
      rw [show G t-C=(G t-G i)-(C-G i) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add (hG t ht) hC').trans_eq (by ring))
    refine (norm_ginibrePinnedGramRatio_sub_one_le C (G t) K₀ hC).trans (add_le_add ?_ hK₁)
    exact (mul_le_mul (mul_le_mul hCi hDiff (norm_nonneg _) hK) hK₀ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hAng : ‖(u j).valᴴ*(u i).val-1‖≤β :=
    (norm_ginibrePinnedRelativeAngle_sub_one (u i) (u j)).trans_le hAngle
  have h := norm_ginibrePhysicalPinned_cut_tracePair_le Q T D ε u i j hT hD
    (show 0≤4*K^4*γ+K*α by positivity) hβ (show 0≤(k+1:ℝ)*K^2 by positivity) hTrace hAng hNear
  have hEq : (k+1:ℝ)*K^2*((k+1:ℝ)* |ε| *‖D‖*β)+
      ((k+1:ℝ)*‖T‖*(4*K^4*γ+K*α))*(k+1:ℝ)=c := by unfold c; ring
  exact ⟨h.1.trans_eq hEq,h.2.trans_eq hEq⟩

set_option maxHeartbeats 4000000 in
theorem norm_ginibrePhysicalPinned_gaugedResidual_entries_le
    (Q : V) (B D : M) (ε : ℝ) (hε : 0≤ε) (u : J→U) {K : ℝ} (hK : 1≤K)
    (hB : ‖B‖≤K) (hD : ‖D‖≤K)
    (hFrame : ∀ i,‖ginibreRingBlockRows Q i‖≤K ∧ ‖(ginibreRingBlockRows Q i)⁻¹‖≤K) :
    let F₀ (i : J) := (ginibreRingBlockRows Q i)ᴴ*ginibreRingBlockRows Q i
    (∀ i,‖(∑ j,ginibreRingOrdinaryWeight i j • F₀ j : M)⁻¹‖≤K) →
    let X := ginibreRingResidualBySite Q ((ε:ℂ) • B) D ε*ginibreRingCutAmplitudeTransfer Q
    let Z := crossoverPhysicalGaugedResidual u X
    ∀ i j,‖Z i j‖≤ε*((k+1:ℝ)^8*K^4*(K^2+K^6)) := by
  intro F₀ hS X Z i j
  let A t := ginibreRingBlockRows Q t ⊗ₖ (1:M)
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hK₂ : K≤K^2 := by nlinarith [sq_nonneg (K-1)]
  have hQ (t : J) : ‖F₀ t‖≤K^2 := by
    unfold F₀
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,pow_two]
    exact mul_le_mul (hFrame t).1 (hFrame t).1 (norm_nonneg _) hK₀
  have hA (t : J) : ‖A t‖≤K^2 :=
    ((l2_norm_ginibreKronecker_one_le (ginibreRingBlockRows Q t)).trans (hFrame t).1).trans hK₂
  have hAi (t : J) : ‖(A t)⁻¹‖≤K^2 := by
    unfold A
    rw [Matrix.inv_kronecker,inv_one]
    exact ((l2_norm_ginibreKronecker_one_le (ginibreRingBlockRows Q t)⁻¹).trans (hFrame t).2).trans hK₂
  have hX : X=crossoverArcLiftedSourceResidual F₀ D B 0 A (fun t ↦ (A t)⁻¹) ε := by
    unfold X
    rw [← ginibreRingSpatialResidualBySite_zero,
      ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_eq_liftedSource]
  let C := ε*((k+1:ℝ)^4*(K^2)^2*(K^2+(K^2)^3))
  have hC : 0≤C := by unfold C; positivity
  have hXe (i j : J×P) : ‖X i j‖≤C := by
    rw [hX]
    exact norm_crossoverArcLiftedSourceResidual_entry_le F₀ D B 0 A (fun t ↦ (A t)⁻¹) hε (sq_nonneg K)
      (fun _ ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hD.trans hK₂)
      (fun _ ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hB.trans hK₂)
      hQ (fun t ↦ (hS t).trans hK₂) hA hAi i.1 j.1 i.2 j.2
  refine (norm_crossoverPhysicalGaugedResidual_entry_le u X hC hXe i j).trans_eq ?_
  simp only [C,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

set_option maxHeartbeats 7800000 in
theorem tendsto_trace_crossoverPhysicalPinnedResidual_of_slow_frames_movingSources
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    {δ K M₀ : ℝ} (hδ : 0<δ) (hK : 1≤K) (hM₀ : 0≤M₀)
    (hL : ∀ᶠ n in atTop,3≤l n+1) (ha : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (g h R : ∀ n,Fin (l n+1)→M) (u : ∀ n,Fin (l n+1)→U)
    (Q : ∀ n,Matrix (Fin (l n+1)×F) F ℂ) (c : ℕ→ℂ) (hc : ∀ n,c n≠0)
    (B D : ℕ→M) (hB : ∀ n,‖B n‖≤K) (hD : ∀ n,‖D n‖≤K)
    (hBt : ∀ n,(B n).trace=0) (hDt : ∀ n,(D n).trace=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) (hScale : ∀ᶠ n in atTop,ε n≤M₀/(l n+1:ℝ)) :
    let H n i := ginibreRingBlockRows (Q n) i
    let S n i := (∑ j,ginibreRingOrdinaryWeight i j • ((H n j)ᴴ*H n j) : M)
    let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (u n) (a n)
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let X n := ginibreRingResidualBySite (c n • Q n) ((ε n:ℂ) • B n) (D n) (ε n)*
      ginibreRingCutAmplitudeTransfer (c n • Q n)
    let Z n := crossoverPhysicalGaugedResidual (u n) (X n)
    (∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i j,‖(G n-A n) i j‖≤η n) →
    (∀ᶠ n in atTop,∀ i,IsUnit (H n i).det ∧ ‖H n i‖≤K ∧ ‖(H n i)⁻¹‖≤K ∧
      IsUnit (S n i).det ∧ ‖(S n i)⁻¹‖≤K) →
    (∀ m,∀ η>0,∀ᶠ n in atTop,∀ i j,cyclicBlockDistance i j≤m →
      ‖H n i-H n j‖≤η ∧ ‖(u n i).val-(u n j).val‖≤η) →
    Tendsto (fun n ↦ ((G n)⁻¹*Z n).trace) atTop (𝓝 0) := by
  intro H S G A X Z hNear hTube hOsc
  let X₀ n := ginibreRingResidualBySite (Q n) ((ε n:ℂ) • B n) (D n) (ε n)*ginibreRingCutAmplitudeTransfer (Q n)
  have hX : ∀ᶠ n in atTop,X n=X₀ n := by
    filter_upwards [hTube] with n hn
    unfold X X₀
    simp only [← ginibreRingSpatialResidualBySite_zero]
    exact ginibreRingSpatialResidualBySite_mul_cutAmplitudeTransfer_smul_frame (Q n) (B n) (D n) 0 (ε n) (hc n)
      (fun i ↦ (hn i).2.2.2.1) (fun i ↦ (ginibreKronecker_one_det_inv (H n i) (hn i).1).1)
  have hK₀ : 0≤K := zero_le_one.trans hK
  let p := (k+1:ℝ)^8*K^4*(K^2+K^6)
  let U₀ := (k+1:ℝ)^2
  let C := U₀*(K^2*K*2+K*(4*K^4*(2*K)+K*(2*K)))
  let D₀ := U₀*(K^2*K+K*(4*K^4+K))
  have hE₀ : 0≤M₀*p := by unfold p; positivity
  have hC₀ : 0≤M₀*C := by unfold C U₀; positivity
  have hD₀ : 0≤D₀ := by unfold D₀ U₀; positivity
  have hAbs : ∀ᶠ n in atTop,∀ i j,‖Z n i j‖≤(M₀*p)/(l n+1:ℝ) := by
    filter_upwards [hX,hTube,hScale] with n hn hu hs i j
    have h := norm_ginibrePhysicalPinned_gaugedResidual_entries_le (Q n) (B n) (D n) (ε n) (hε n) (u n) hK (hB n) (hD n)
      (fun i ↦ ⟨(hu i).2.1,(hu i).2.2.1⟩) (fun i ↦ (hu i).2.2.2.2) i j
    change ‖crossoverPhysicalGaugedResidual (u n) (X₀ n) i j‖≤ε n*p at h
    change ‖crossoverPhysicalGaugedResidual (u n) (X n) i j‖≤_
    rw [hn]
    exact h.trans ((mul_le_mul_of_nonneg_right hs (by unfold p; positivity)).trans_eq (by ring))
  have hBt' (n : ℕ) : (((ε n:ℂ) • B n):M).trace=0 := by
    rw [Matrix.trace_smul,hBt n,smul_zero]
  let e n := ginibreRingAugmentedTensorEquiv (l n) (k+1)
  let E n := (Z n).submatrix (e n) (e n)
  let b₁₂ n (i j : Fin (l n+1)) := ‖(ginibreSiteEdgeBlock (E n) (.inl i) (.inr j)).trace‖
  let b₂₁ n (i j : Fin (l n+1)) := ‖(ginibreSiteEdgeBlock (E n) (.inr i) (.inl j)).trace‖
  have hPair (n : ℕ) (hln : 3≤l n+1) (hx : X n=X₀ n)
      (hn : ∀ i,IsUnit (H n i).det ∧ ‖H n i‖≤K ∧ ‖(H n i)⁻¹‖≤K ∧
        IsUnit (S n i).det ∧ ‖(S n i)⁻¹‖≤K)
      {α β γ : ℝ} (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ)
      (i j : Fin (l n+1)) (hClose : ‖H n i-H n j‖≤α)
      (hAngle : ‖(u n i).val-(u n j).val‖≤β)
      (hStep : ∀ t,ginibreRingOrdinaryWeight i t≠0 → ‖H n t-H n i‖≤γ) :
      let b := ε n*(U₀*(K^2*K*β+K*(4*K^4*γ+K*α)))
      b₁₂ n i j≤b ∧ b₂₁ n j i≤b := by
    intro b
    have h := norm_ginibrePhysicalPinned_tracePair_le_frameOscillation hln (Q n) ((ε n:ℂ) • B n) (D n)
      (ε n) (u n) i j (hBt' n) (hDt n) hK₀ hα hβ hγ (fun t ↦ ⟨(hn t).2.1,(hn t).2.2.1⟩)
      (hn j).1 hClose hAngle hStep (hn i).2.2.2.1 (hn i).2.2.2.2
    let E₀ := (crossoverPhysicalGaugedResidual (u n) (X₀ n)).submatrix (e n) (e n)
    have hE : E n=E₀ := by unfold E Z E₀; rw [hx]
    have he : (k+1:ℝ)^2*(K^2* |ε n| *‖D n‖*β+‖((ε n:ℂ) • B n : M)‖*(4*K^4*γ+K*α))≤b := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hε n),abs_of_nonneg (hε n)]
      unfold b U₀
      calc
        _ ≤ (k+1:ℝ)^2*(K^2*ε n*K*β+ε n*K*(4*K^4*γ+K*α)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hD n) (mul_nonneg (sq_nonneg _) (hε n))) hβ
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hB n) (hε n)) (by positivity)
        _ = _ := by ring
    change ‖(ginibreSiteEdgeBlock E₀ (.inl i) (.inr j)).trace‖≤_ ∧
      ‖(ginibreSiteEdgeBlock E₀ (.inr j) (.inl i)).trace‖≤_ at h
    simpa only [b₁₂,b₂₁,hE] using And.imp (fun h ↦ h.trans he) (fun h ↦ h.trans he) h
  have hAll : ∀ᶠ n in atTop,∀ i j,b₁₂ n i j≤(M₀*C)/(l n+1:ℝ) ∧ b₂₁ n i j≤(M₀*C)/(l n+1:ℝ) := by
    filter_upwards [hL,hX,hTube,hScale] with n hn hx hu hs i j
    have hP (i j : Fin (l n+1)) : ‖H n i-H n j‖≤2*K :=
      (norm_sub_le _ _).trans ((add_le_add (hu i).2.1 (hu j).2.1).trans_eq (by ring))
    have hU (i j : Fin (l n+1)) : ‖(u n i).val-(u n j).val‖≤2 := by
      have hU₀ (i : Fin (l n+1)) : ‖(u n i).val‖≤1 := by
        exact (CStarRing.norm_coe_unitary (u n i)).le
      exact (norm_sub_le _ _).trans (by linarith only [hU₀ i,hU₀ j])
    have hBoth (i j : Fin (l n+1)) : b₁₂ n i j≤ε n*C ∧ b₂₁ n j i≤ε n*C :=
      hPair n hn hx hu (by positivity) (by norm_num) (by positivity) i j (hP i j) (hU i j) (fun t _ ↦ hP t i)
    have hC : ε n*C≤(M₀*C)/(l n+1:ℝ) :=
      (mul_le_mul_of_nonneg_right hs (by unfold C U₀; positivity)).trans_eq (by ring)
    exact ⟨(hBoth i j).1.trans hC,(hBoth j i).2.trans hC⟩
  have hSmall : ∀ m,∀ η>0,∀ᶠ n in atTop,∀ i j,cyclicBlockDistance i j≤m →
      b₁₂ n i j≤η/(l n+1:ℝ) ∧ b₂₁ n i j≤η/(l n+1:ℝ) := by
    intro m η hη
    let bnd := η/(M₀*D₀+1)
    have hBnd : 0<bnd := by unfold bnd; positivity
    filter_upwards [hL,hX,hTube,hScale,hOsc (max m 1) bnd hBnd] with n hn hx hu hs ho i j hij
    have hLocal (i j : Fin (l n+1)) (hij : cyclicBlockDistance i j≤m) :
        b₁₂ n i j≤ε n*(D₀*bnd) ∧ b₂₁ n j i≤ε n*(D₀*bnd) := by
      have h := ho i j (hij.trans (le_max_left _ _))
      have hStep (t : Fin (l n+1)) (ht : ginibreRingOrdinaryWeight i t≠0) : ‖H n t-H n i‖≤bnd := by
        have hi : cyclicBlockDistance i t≤1 := by
          apply cyclicBlockDistance_le_one_of_adjacent
          by_contra! hh
          exact ht (by simp [ginibreRingOrdinaryWeight,hh])
        rw [cyclicBlockDistance_comm] at hi
        exact (ho t i (hi.trans (le_max_right _ _))).1
      have he : ε n*(U₀*(K^2*K*bnd+K*(4*K^4*bnd+K*bnd)))=ε n*(D₀*bnd) := by unfold D₀; ring
      have h' := hPair n hn hx hu hBnd.le hBnd.le hBnd.le i j h.1 h.2 hStep
      simpa only [he] using h'
    have hη' : M₀*(D₀*bnd)≤η := by
      unfold bnd
      rw [← mul_assoc,← mul_div_assoc]
      exact (div_le_iff₀ (by positivity : 0<M₀*D₀+1)).mpr (by nlinarith only [hη])
    have hBound : ε n*(D₀*bnd)≤η/(l n+1:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hη' (by positivity)
    exact ⟨(hLocal i j hij).1.trans hBound, (hLocal j i (cyclicBlockDistance_comm i j ▸ hij)).2.trans hBound⟩
  exact tendsto_trace_crossoverPhysicalActualResidual_away_from_cut l hl a hδ hC₀ hE₀ hL ha g h R u X
    hNear hAbs hAll (fun m η hη ↦ (hSmall m η hη).mono fun _ hn i j _ hj ↦ hn i j hj)

set_option maxHeartbeats 7800000 in
theorem tendsto_trace_crossoverPhysicalPinnedResidual_of_slow_frames
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (a : ℕ→ℂ)
    {δ K M₀ : ℝ} (hδ : 0<δ) (hK : 1≤K) (hM₀ : 0≤M₀)
    (hL : ∀ᶠ n in atTop,3≤l n+1) (ha : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (g h R : ∀ n,Fin (l n+1)→M) (u : ∀ n,Fin (l n+1)→U)
    (Q : ∀ n,Matrix (Fin (l n+1)×F) F ℂ) (c : ℕ→ℂ) (hc : ∀ n,c n≠0)
    (B D : M) (hB : ‖B‖≤K) (hD : ‖D‖≤K) (hBt : B.trace=0) (hDt : D.trace=0)
    (ε : ℕ→ℝ) (hε : ∀ n,0≤ε n) (hScale : ∀ᶠ n in atTop,ε n≤M₀/(l n+1:ℝ)) :
    let H n i := ginibreRingBlockRows (Q n) i
    let S n i := (∑ j,ginibreRingOrdinaryWeight i j • ((H n j)ᴴ*H n j) : M)
    let G n := ginibreRingGaugedAugmented (g n) (h n) (R n) (u n) (a n)
    let A n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let X n := ginibreRingResidualBySite (c n • Q n) ((ε n:ℂ) • B) D (ε n)*
      ginibreRingCutAmplitudeTransfer (c n • Q n)
    let Z n := crossoverPhysicalGaugedResidual (u n) (X n)
    (∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,0≤η n ∧ ∀ i j,‖(G n-A n) i j‖≤η n) →
    (∀ᶠ n in atTop,∀ i,IsUnit (H n i).det ∧ ‖H n i‖≤K ∧ ‖(H n i)⁻¹‖≤K ∧
      IsUnit (S n i).det ∧ ‖(S n i)⁻¹‖≤K) →
    (∀ m,∀ η>0,∀ᶠ n in atTop,∀ i j,cyclicBlockDistance i j≤m →
      ‖H n i-H n j‖≤η ∧ ‖(u n i).val-(u n j).val‖≤η) →
    Tendsto (fun n ↦ ((G n)⁻¹*Z n).trace) atTop (𝓝 0) := by
  exact tendsto_trace_crossoverPhysicalPinnedResidual_of_slow_frames_movingSources l hl a hδ hK hM₀
    hL ha g h R u Q c hc (fun _ ↦ B) (fun _ ↦ D) (fun _ ↦ hB) (fun _ ↦ hD)
    (fun _ ↦ hBt) (fun _ ↦ hDt) ε hε hScale

end NHBandPoisson
