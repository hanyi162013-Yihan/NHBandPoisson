module

public import NHBandPoisson.CrossoverPhysicalSpatialPositiveDefectCompression
public import NHBandPoisson.CrossoverBulkClippedReferenceEnvelope
public import NHBandPoisson.CrossoverPositiveRadialRowCost

/-! At the spectral origin the actual special determinant is bounded
with simultaneous positive, radial and angular defects. The extensive
reference and the row comparison retain their separate local costs. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => F[k] × F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

set_option maxHeartbeats 6200000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_all_defects_in_bulk_fixed_radius (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ d C A H₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧ 1 ≤ H₀ ∧
      ∀ {τ θ : ℝ}, 0 ≤ τ → 0 < θ → ∃ b : ℕ, 0 < b ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ {l : ℕ}, 3 ≤ l+1 → b ≤ l+1 →
    ∀ (x : X[k,l]) (T : Finset J[l]),
    (∀ i ∉ T, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
    ∀ s : ℂ,δ≤1-‖s‖^2 → ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k])
      (B D : M[k]) (a : J[l] → ℂ) (ε r q : ℝ),
    Matrix.diagonal z = s • (1:M[k]) + (ε:ℂ) • D →
    0 ≤ r → r ≤ d → 0 ≤ q → q+Real.pi/(l+1:ℝ) ≤ d/2 →
    ∀ (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ), Uᴴ*U=1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ=1 →
    let R' (i : J[l]) := R i-(‖s‖^2:ℝ) • (1:M[k])
    let S := crossoverWishartRadiusDefectSites r R
    let A₀ := crossoverAngularRadiusDefectSites q Y
    let m := 6*T.card+S.card+A₀.card
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖^2) : ℂ)^Fintype.card P[k]
    let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T
    let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
    let c := ∑ i∈T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    let p := Fintype.card (P[k] ⊕ P[k])
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1:M[k]) + (ε:ℂ) • (B-a i • 1)) a ε V U R' Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
      Real.exp (K*(1+(j:ℝ)+T.card)+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+
        A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
        C*(1+(m:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy R+
          (∑ i, ginibreRingAngularGap Y i)+c)) *
      ((H₀*(l+1:ℝ))^(p*m) * ∏ i∈S, (1+‖R i‖)^p) := by
  obtain ⟨d₁,C₁,hd₁,hC₁,HSpec⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_positive_clipped_rows_fixed_radius
      k (β:=1) hδ (by norm_num)
  obtain ⟨d₂,C₂,A,hd₂,hC₂,hA,hRef⟩ :=
    exists_norm_crossoverBulkClippedReference_det_ratio_le_positive_defect_energy k hδ
  let d := min 1 (min d₁ d₂)
  let p := Fintype.card (P[k] ⊕ P[k])
  let b₀ := 7*(k+1:ℝ)^2*(3*(p:ℝ))
  let H₀ := 6*5^8*(2+4*C₁*(p:ℝ)*(1+b₀))
  let C := C₂+(k+1:ℝ)^2+8*(p:ℝ)
  have hd : 0 < d := lt_min zero_lt_one (lt_min hd₁ hd₂)
  have hH₀ : 1 ≤ H₀ := by
    unfold H₀
    have h : 0 ≤ 4*C₁*(p:ℝ)*(1+b₀) := by unfold b₀; positivity
    nlinarith only [h]
  refine ⟨d,C,A,H₀,hd,by unfold C; positivity,hA,hH₀,?_⟩
  intro τ θ hτ hθ
  obtain ⟨b,hb,K,hK,hSpec⟩ := HSpec hτ hθ
  refine ⟨b,hb,K,hK,?_⟩
  intro l hL hbL x T hx s hs z R Y B D a ε r q hz hr hrd hq hqd U hU V hV R' S A₀ m Δ g₀ j y c p' M₁
  let Q := crossoverPositiveFrameDefectRows T ∪ (S ∪ A₀)
  let g := ginibrePhysicalFrameBackward x
  let h := ginibrePhysicalFrameForward x
  let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) s
  let G := ginibreRingGaugedAugmented g h R' Y s
  let H := 2+4*C₁*(l+1:ℝ)*(p:ℝ)*(1+b₀)
  let J₀ := (H₀*(l+1:ℝ))^(p*m)
  let F₀ := ∏ i∈S, (1+‖R i‖)^p
  have hd₁' : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂' : d ≤ d₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hdOne : d ≤ 1 := min_le_left _ _
  have hSmall (i : J[l]) (hi : i ∉ T) :
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8 :=
    (hx i hi).trans (div_le_div_of_nonneg_right hdOne (by norm_num : (0:ℝ) ≤ 8))
  have hx₀ (i : J[l]) (hi : i ∉ T) (v : GinibreHermitianComponent (k+1)) :
      |ginibreHermitianTangentComponent (ginibreFrameClosedTangentField x i) v| ≤ 1 :=
    ((abs_ginibreHermitianTangentComponent_le_size _ v).trans (hSmall i hi)).trans (by norm_num)
  have hLoc (i : J[l]) (hi : i ∉ Q) (v : J[l]) (hv : cyclicBlockDistance i v ≤ 1) :
      ‖g v-1‖ ≤ d₁ ∧ ‖h v-1‖ ≤ d₁ := by
    have ht : i ∉ crossoverPositiveFrameDefectRows T := fun ht => hi (Finset.mem_union_left _ ht)
    obtain ⟨hg,hh⟩ := crossoverPhysicalFrameClipped_agrees_near_retained x T ht hv
    change ‖ginibrePhysicalFrameBackward x v-1‖ ≤ d₁ ∧ ‖ginibrePhysicalFrameForward x v-1‖ ≤ d₁
    rw [hg,hh]
    have h₀ := crossoverPhysicalFrameClipped_locally_small x T hd.le hdOne hx v
    exact ⟨h₀.1.trans hd₁',h₀.2.trans hd₁'⟩
  have hRad (i : J[l]) (hi : i∉Q) : ‖R i-1‖ ≤ d₁ := by
    have hn : i ∉ S := fun hh => hi (Finset.mem_union_right _ (Finset.mem_union_left _ hh))
    exact (show ‖R i-1‖ ≤ r from le_of_not_gt fun hh => hn (by
      simp [S,crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect,hh])).trans (hrd.trans hd₁')
  have hAng (i : J[l]) (hi : i∉Q) (v : J[l]) (hv : cyclicBlockDistance i v ≤ 1) :
      ‖(Y i).val-(Y v).val‖ ≤ d₁/2 := by
    have hn : i ∉ A₀ := fun hh => hi (Finset.mem_union_right _ (Finset.mem_union_right _ hh))
    have hq₁ : q ≤ d/2 := by nlinarith only [hqd,div_nonneg Real.pi_pos.le (by positivity : (0:ℝ) ≤ l+1)]
    exact (show ‖(Y i).val-(Y v).val‖ ≤ q from le_of_not_gt fun hh =>
      hn ((mem_crossoverAngularRadiusDefectSites q Y i).mpr ⟨v,hv,hh⟩)).trans
        (hq₁.trans (div_le_div_of_nonneg_right hd₁' (by norm_num)))
  have hDelta (i : J[l]) : R' i-((1-‖s‖^2:ℝ):ℂ) • (1:M[k])=R i-1 := by
    have hSmul (z : ℝ) : (z:ℂ) • (1:M[k])=z • (1:M[k]) := by
      ext i j
      simp [Complex.real_smul]
    rw [hSmul]
    unfold R'
    module
  have hSpectral := hSpec hL hbL x T hx₀ s hs z R' Y a B D ε Q
    hz hLoc (fun i hi ↦ (hDelta i).symm ▸ hRad i hi) hAng U hU hV
  have hReference := hRef hL s hs x T R Y hr (hrd.trans hd₂') hq
    (hqd.trans ((div_le_self hd.le (by norm_num)).trans hd₂'))
    (fun i hi => (hx i hi).trans (div_le_div_of_nonneg_right hd₂' (by norm_num)))
  have hCount : Q.card ≤ m := by
    unfold Q m
    have h₁ := Finset.card_union_le (crossoverPositiveFrameDefectRows T) (S ∪ A₀)
    have h₂ := Finset.card_union_le S A₀
    have h₃ := card_crossoverPositiveFrameDefectRows_le T
    omega
  have hRowInitial : (∏ i∈Q, (H*(((1+‖g i‖+‖h i‖)^4)*
      ((1+‖g (finRotate (l+1) i)‖+‖h (finRotate (l+1) i)‖)^4)*(1+‖R' i‖)))^p)≤
      ∏ i∈Q, ((2*H)*(((1+‖g i‖+‖h i‖)^4)*
      ((1+‖g (finRotate (l+1) i)‖+‖h (finRotate (l+1) i)‖)^4)*(1+‖R i‖)))^p := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ pow_le_pow_left₀ (by positivity) ?_ _
    have hs₀ : ‖s‖^2≤1 := by linarith only [hs,hδ]
    have hR₀ : ‖R' i‖≤‖R i‖+‖s‖^2 := by
      unfold R'
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),norm_one,mul_one]
    have hRadial : 1+‖R' i‖≤2*(1+‖R i‖) := by linarith only [hR₀,hs₀,norm_nonneg (R i)]
    calc
      _ ≤ H*((1+‖g i‖+‖h i‖)^4*(1+‖g (finRotate (l+1) i)‖+‖h (finRotate (l+1) i)‖)^4*
          (2*(1+‖R i‖))) := by gcongr
      _ = _ := by ring
  have hRow0 := prod_crossoverPhysicalDefectRowCost_le_positive_radial x T Q R p (hrd.trans hdOne)
    (show 0≤2*H by unfold H b₀; positivity) hSmall
    (fun i hi => Finset.mem_union_right _ (Finset.mem_union_left _ hi))
  have hLen : (1:ℝ) ≤ l+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hBase : 3*5^8*(2*H) ≤ H₀*(l+1:ℝ) := by
    unfold H H₀
    nlinarith only [hLen]
  have hCharge : (3*5^8*(2*H))^(p*Q.card) ≤ J₀ := by
    refine (pow_le_pow_left₀ (by unfold H b₀; positivity) hBase _).trans ?_
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hH₀ hLen) (Nat.mul_le_mul_left p hCount)
  have hF₀ : 0 ≤ F₀ := Finset.prod_nonneg (fun _ _ => by positivity)
  have hRow := hRowInitial.trans (hRow0.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCharge (Real.exp_nonneg (8*(p:ℝ)*c))) hF₀))
  have hExp := mul_le_mul_of_nonneg_right hReference (Real.exp_nonneg (K*(1+(j:ℝ)+T.card)+
    θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c))
  dsimp only at hSpectral hExp hRow
  have hBase' := mul_le_mul_of_nonneg_left hExp (norm_nonneg ((ginibreFramePhysicalJacobian x)^(k+1)))
  have hCombined := hSpectral.trans (mul_le_mul
    (by simpa only [← mul_assoc] using hBase') hRow (by positivity) (by positivity))
  refine hCombined.trans ?_
  change _ ≤ ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
      Real.exp (K*(1+(j:ℝ)+T.card)+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+
        A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
        C*(1+(m:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy R+
          (∑ i, ginibreRingAngularGap Y i)+c)) * (J₀*F₀)
  have hc : 0 ≤ c := Finset.sum_nonneg (fun _ _ => add_nonneg zero_le_one
    (div_nonneg (crossoverPositiveDefectSiteCost_nonneg _) schurScalarCoercivityConstant_pos.le))
  have hE := ginibreFrameFieldEnergy_nonneg y
  have hR₀ := ginibreWishartFieldClippedOperatorEnergy_nonneg R
  have hA₀ : 0 ≤ ∑ i, ginibreRingAngularGap Y i :=
    Finset.sum_nonneg (fun i _ => (ginibreRingAngularGap_range Y i).1)
  have hm : (Q.card:ℝ) ≤ m := by exact_mod_cast hCount
  calc
    _ = ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
          C₂*(1+(Q.card:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy R+
            (∑ i, ginibreRingAngularGap Y i)+c)) *
        Real.exp (K*(1+(j:ℝ)+T.card)+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+(k+1:ℝ)^2*c) *
        Real.exp (8*(p:ℝ)*c)) * (J₀*F₀) := by
      change ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
        Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
          C₂*(1+(Q.card:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy R+
            (∑ i, ginibreRingAngularGap Y i)+c)) *
        Real.exp (K*(1+(j:ℝ)+T.card)+θ*(l+1:ℝ)*ginibreComplexFrobeniusSq M₁+(k+1:ℝ)^2*c) *
        (J₀*Real.exp (8*(p:ℝ)*c)*F₀) = _
      rw [mul_assoc θ]
      ring
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) (by unfold J₀ F₀; positivity)
      unfold C
      have hCterm := mul_le_mul_of_nonneg_left hm hC₂.le
      have hs : 0 ≤ 1+(m:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy R+
          (∑ i, ginibreRingAngularGap Y i) := by positivity
      have hh := mul_nonneg (show 0 ≤ (k+1:ℝ)^2+8*(p:ℝ) by positivity) hs
      nlinarith only [hCterm,hh]

set_option maxHeartbeats 6200000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_all_defects_in_bulk (k : ℕ)
    {δ τ θ : ℝ} (hδ : 0<δ) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A H₀ : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧ 1 ≤ H₀ ∧
    ∀ {l : ℕ}, 3 ≤ l+1 → b ≤ l+1 →
    ∀ (x : X[k,l]) (T : Finset J[l]),
    (∀ i ∉ T, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
    ∀ s : ℂ,δ≤1-‖s‖^2 → ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary F[k])
      (B D : M[k]) (a : J[l] → ℂ) (ε r q : ℝ),
    Matrix.diagonal z = s • (1:M[k]) + (ε:ℂ) • D →
    0 ≤ r → r ≤ d → 0 ≤ q → q+Real.pi/(l+1:ℝ) ≤ d/2 →
    ∀ (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ), Uᴴ*U=1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ=1 →
    let R' (i : J[l]) := R i-(‖s‖^2:ℝ) • (1:M[k])
    let S := crossoverWishartRadiusDefectSites r R
    let A₀ := crossoverAngularRadiusDefectSites q Y
    let m := 6*T.card+S.card+A₀.card
    let Δ := (ginibreTangentFourierDeterminant l (‖s‖^2) : ℂ)^Fintype.card P[k]
    let g₀ := crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) T
    let j := ginibreGreedyIntervalCount (ginibreFrameIntervalTransferLog g₀) τ
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T
    let c := ∑ i∈T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    let p := Fintype.card (P[k] ⊕ P[k])
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1:M[k]) + (ε:ℂ) • (B-a i • 1)) a ε V U R' Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x)^(k+1)‖ *
      Real.exp (K*(1+(j:ℝ)+T.card)+θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁)+
        A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|+
        C*(1+(m:ℝ)+ginibreFrameFieldEnergy y+ginibreWishartFieldClippedOperatorEnergy R+
          (∑ i, ginibreRingAngularGap Y i)+c)) *
      ((H₀*(l+1:ℝ))^(p*m) * ∏ i∈S, (1+‖R i‖)^p) := by
  obtain ⟨d,C,A,H₀,hd,hC,hA,hH₀,H⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_all_defects_in_bulk_fixed_radius k hδ
  obtain ⟨b,hb,K,hK,h⟩ := H hτ hθ
  exact ⟨b,hb,d,K,C,A,H₀,hd,hK,hC,hA,hH₀,h⟩

end NHBandPoisson
