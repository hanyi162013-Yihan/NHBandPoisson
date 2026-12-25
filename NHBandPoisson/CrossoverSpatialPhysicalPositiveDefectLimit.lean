module

public import NHBandPoisson.CrossoverPositivePhysicalFrameMarkedBound
public import NHBandPoisson.CrossoverPhysicalSpatialFullStrictMass
public import NHBandPoisson.CrossoverPositiveRetainedWeightedLimit
public import NHBandPoisson.CrossoverPositiveDefectMarkedReadout

/-! The full centered spatial absolute integral loses the positive
defect sectors, including the sectors where radial and angular
failures occur at the same time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "I[" k "]" => F[k] × F[k]
local notation "X[" k "," l "]" => (K[k] → RingIncrements (l+1))
local notation "Y[" k "," l "]" => (Fin l → HermitianMatrixCoordinates (k+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

def crossoverSpatialPositiveFreeCoordinates {k l : ℕ} (x : X[k,l]) : Y[k,l] :=
  (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1

private theorem norm_crossoverPhysicalPositiveDefect_source_le {k l : ℕ} (z : F[k] → ℂ)
    (D : M[k]) (a : J[l] → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = (ε:ℂ) • D)
    {A : ℝ} (hA : 0 ≤ A) (hD : ∀ i, ginibreHilbertSchmidtSq (D-a i • (1:M[k])) ≤ A)
    (i : J[l]) (j : F[k]) : ‖z j-(ε:ℂ)*a i‖ ≤ |ε| *Real.sqrt A := by
  let U := D-a i • (1:M[k])
  have hz' : z j = (ε:ℂ)*D j j := by
    have h := congrArg (fun M : M[k] => M j j) hz
    simpa only [Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul] using h
  have hEntry : U j j = D j j-a i := by simp [U,Matrix.smul_apply,smul_eq_mul]
  rw [hz',← mul_sub,← hEntry,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Real.le_sqrt (norm_nonneg _) hA).mpr
  have h := hD i
  change ginibreHilbertSchmidtSq U ≤ A at h
  rw [ginibreHilbertSchmidtSq_eq_sum] at h
  have hRow : ‖U j j‖^2 ≤ ∑ i, ‖U j i‖^2 :=
    Finset.single_le_sum (f:=fun i : F[k] => ‖U j i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (hRow.trans (Finset.single_le_sum (f:=fun i : F[k] => ∑ t, ‖U i t‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))).trans h

set_option maxHeartbeats 7600000 in
theorem exists_tendsto_crossoverSpatialPhysicalPositiveDefectStrictMass (k : ℕ)
    {H D₀ A₀ β : ℝ} (hH : 0 < H) (hD₀ : 0 ≤ D₀) (hβ : 0 < β) :
    ∃ p₀ : ℕ, ∃ r₀ > (0:ℝ),
      (∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r₀ →
        ∀ p, |ginibreHermitianTangentComponent x p| ≤ β) ∧
      ∀ (l W : ℕ → ℕ), Tendsto l atTop atTop → Tendsto W atTop atTop →
      (∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*(W n:ℝ)) →
      ∀ (z : (n : ℕ) → F[k] → ℂ) (D : ℕ → M[k])
        (a : (n : ℕ) → J[l n] → ℂ) (ε : ℕ → ℝ),
      (∀ᶠ n in atTop, Matrix.diagonal (z n) = (ε n:ℂ) • D n ∧
        ((W n+p₀:ℕ):ℝ)*(l n+1:ℝ)*(ε n)^2 = 1 ∧
        (∀ i, ‖a n i‖ ≤ A₀) ∧ (∀ i, ginibreHilbertSchmidtSq (D n-a n i • (1:M[k])) ≤ D₀)) →
      ∀ (U : (n : ℕ) → X[k,l n] → N[k,l n]),
      (∀ᶠ n in atTop, ∀ x,
        let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights
          (ginibreFramePhysicalPrefix x)
        (U n x)ᴴ*(U n x) = 1 ∧ (U n x)*(U n x)ᴴ+V*Vᴴ = 1) →
      ∀ {m : ℝ≥0∞}, m ≠ 0 → (∀ᶠ n in atTop,
        m ≤ ginibreFrameTrueTangentMeasure k (l n) (W n+p₀) 0 Set.univ) →
      Tendsto (fun n =>
        ∫⁻ x : X[k,l n] in {x | crossoverPositiveDefectSet r₀
          (crossoverSpatialPositiveFreeCoordinates x) ≠ ∅},
          crossoverSpatialPhysicalFullStrictMass k (l n) (W n+p₀) x
            (U n x) (z n) (a n) (ε n)
          ∂ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n+p₀) 0) atTop (𝓝 0) := by
  let p := Fintype.card (I[k] ⊕ I[k])
  let d' := Fintype.card K[k]
  let p' := Fintype.card P[k]
  let t := 12*p+(d'+p')
  obtain ⟨τ,hτ,HM⟩ := exists_tendsto_crossoverPositiveRetainedWeightedHaar_div k t
    (δ:=1) (by norm_num) (by norm_num) hH
  obtain ⟨b,hb,d,K,C,A,H₀,hd,hK,hC,hA,hH₀,HS⟩ :=
    exists_crossoverSpatialPhysicalFullStrictMass_le k hτ.le hH
  obtain ⟨K₀,C₀,s,hK₀,hC₀,hs,HF⟩ := exists_crossoverSpatialPositiveRetainedFactor_mul_jacobian_le
    k hK hC.le hH₀ hH
  let w₀ := Real.sqrt (Fintype.card K[k]:ℝ)
  have hw₀ : 0 < w₀ := by
    unfold w₀
    apply Real.sqrt_pos_of_pos
    rw [card_ginibreHermitianComponent]
    positivity
  let e₀ := min β (d/(8*w₀))
  have he₀ : 0 < e₀ := lt_min hβ (by positivity)
  obtain ⟨p₀,r₀,hr₀,hChart,HMark⟩ := HM hK hs hC.le he₀ hC₀ hK₀.le
  obtain ⟨j₀,hj₀,HLast⟩ := exists_crossoverPositiveDefectSiteCost_upper_on_ball k r₀
  obtain ⟨C₁,hC₁,HJac⟩ := HF hj₀
  let r := min (1/2) d
  let ρ := d/4
  have hr : 0 < r := lt_min (by norm_num) hd
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨q,hq,hqρ,HA⟩ := exists_crossoverSpatialOrdinaryFullMass_with_radialEnergy_le_widthPow k p
    hr (min_le_left _ _) hρ hH (B:=Real.exp C*H₀) (by positivity [zero_lt_one.trans_le hH₀])
    hC.le hD₀ hA hC.le
  refine ⟨p₀,r₀,hr₀,(fun x hx p => (hChart x hx p).trans (min_le_left _ _)),?_⟩
  intro l W hl hW hAspect z D a ε hSource U hU m hm hM
  let W' (n : ℕ) := W n+p₀
  have hW' : Tendsto W' atTop atTop := tendsto_atTop.mpr fun a => by
    filter_upwards [hW.eventually_ge_atTop a] with n hn
    unfold W'
    omega
  have hAspect' : ∀ᶠ n in atTop, (l n+1:ℝ) ≤ H*(W' n:ℝ) := by
    filter_upwards [hAspect] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_left (by unfold W'; exact_mod_cast Nat.le_add_right _ _) hH.le)
  have hLn : ∀ᶠ n in atTop, 3 ≤ l n+1 := by
    filter_upwards [hl.eventually_ge_atTop 2] with n hn
    omega
  have hRatio : ∀ᶠ n in atTop, (l n+1:ℝ)/(W n:ℝ) ≤ H := by
    filter_upwards [hAspect,hW.eventually_ge_atTop 1] with n hAn hWn
    exact (div_le_iff₀ (Nat.cast_pos.mpr (show 0 < W n by omega))).mpr hAn
  let e n := |ε n| *Real.sqrt D₀
  let z' (n : ℕ) (i : J[l n]) (j : F[k]) := z n j-(ε n:ℂ)*a n i
  have hz : ∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ i j, ‖z' n i j‖ ≤ e n := by
    filter_upwards [hSource] with n hn
    exact ⟨by unfold e; positivity, norm_crossoverPhysicalPositiveDefect_source_le
      (z n) (D n) (a n) (ε n) hn.1 hD₀ hn.2.2.2⟩
  have he : ∀ᶠ n in atTop, (W' n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ D₀ := by
    filter_upwards [hSource] with n hn
    change ((W n+p₀:ℕ):ℝ)*(l n+1:ℝ)*(|ε n| *Real.sqrt D₀)^2 ≤ D₀
    rw [mul_pow,sq_abs,Real.sq_sqrt hD₀,← mul_assoc,hn.2.1,one_mul]
  obtain ⟨C₂,hC₂,hRadial⟩ := HA l W' hW' hLn hAspect' e z' hz he
  let J₀ := Real.exp (D₀/8+(21/2)*(k+1:ℝ)*A₀^2)
  let C₃ := C₁*J₀*(((p₀:ℝ)+1)^d')*(2*H*(k+1:ℝ))^p'
  let R := ENNReal.ofReal C₃*C₂
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₂
  let S (n : ℕ) : Set Y[k,l n] := {y | crossoverPositiveDefectSet r₀ y ≠ ∅}
  let Q (n : ℕ) (y : Y[k,l n]) :=
    crossoverPositiveRetainedWeightedHaar r₀ C₀ K₀ (W n:ℝ) 0 t p₀ τ K s C y
  let F (n : ℕ) (y : Y[k,l n]) := Q n y/crossoverPositiveClosedHaarWeight (W' n:ℝ) 0 y
  let Z n := ginibreFrameTangentFreePartition (k+1) (l n) 0 (W' n)
  let g n := (∫⁻ y in S n, Q n y)/Z n
  have hg : Tendsto g atTop (𝓝 0) :=
    HMark (fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num) l W hl hW
      (by simpa only [Nat.cast_succ] using hRatio)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_crossoverPositiveDefectSector r₀ ∅).compl
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_crossoverPositiveRetainedWeightedHaar r₀ C₀ K₀ 0 (W n) t p₀ τ K s C).div
      (measurable_crossoverPositiveClosedHaarWeight (W' n) 0)
  have hDensity (n : ℕ) (y : Y[k,l n]) :
      crossoverPositiveClosedHaarWeight (W' n:ℝ) 0 y * F n y = Q n y := by
    let v := crossoverPositiveClosedHaarWeight (W' n:ℝ) 0 y
    have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hv' : v ≠ ⊤ := ENNReal.ofReal_ne_top
    change v*(Q n y/v)=Q n y
    rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel hv hv',mul_one]
  have hLim : Tendsto (fun n => (R*m⁻¹)*g n) atTop (𝓝 0) := by
    have hC : R*m⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hR (ENNReal.inv_ne_top.mpr hm)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=R*m⁻¹) hg (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (.of_forall fun _ => bot_le) ?_
  have hρθ : ∀ᶠ n in atTop, ρ+Real.pi/(l n+1:ℝ) ≤ d/2 := by
    have hLTop : Tendsto (fun n => (l n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hl)
    have hπ : Tendsto (fun n => Real.pi/(l n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_zero,Function.comp_apply] using
        ((tendsto_inv_atTop_zero.comp hLTop).const_mul Real.pi)
    filter_upwards [hπ.eventually_le_const hρ] with n hn
    unfold ρ at *
    linarith
  filter_upwards [hLn,hl.eventually_ge_atTop b,hAspect,hRatio,hW.eventually_ge_atTop 1,
    hSource,hU,hM,hRadial,hρθ] with n hLn hbn hAn hRn hw₁ hSrc hUn hmn hRad hρn
  let T₀ := crossoverSpatialPositiveFreeCoordinates (k:=k) (l:=l n)
  let μ := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W' n) 0
  have hWpos : 0 < W' n := by unfold W'; omega
  have hN := lintegral_crossoverPositiveMarkedHaar_normalized (k:=k) (n:=l n) (W' n)
    (q:=0) (δ:=1) le_rfl (by norm_num) (by norm_num) (by norm_num) hWpos (hS n) (F n) (hF n)
  change (∫⁻ x in T₀ ⁻¹' S n, F n (T₀ x) ∂μ) =
    (ginibreFrameTrueTangentMeasure k (l n) (W' n) 0 univ)⁻¹ *
      ((∫⁻ y in S n, crossoverPositiveClosedHaarWeight (W' n:ℝ) 0 y * F n y)/Z n) at hN
  simp_rw [hDensity n] at hN
  have hBound (x : X[k,l n]) (hx : x ∈ T₀ ⁻¹' S n) :
      crossoverSpatialPhysicalFullStrictMass k (l n) (W' n) x (U n x) (z n) (a n) (ε n) ≤
        R*F n (T₀ x) := by
    let y := T₀ x
    let T := crossoverPositiveDefectSet r₀ y
    let E := insert (Fin.last (l n)) T
    have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hx
    have hGood (i : J[l n]) (hi : i ∉ T) : ‖ginibreFrameCloseCoordinates y i‖ ≤ r₀ :=
      le_of_not_gt fun h => hi (by simp [T,crossoverPositiveDefectSet,h])
    have hSmall (i : J[l n]) (hi : i ∉ E) :
        ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8 := by
      have h := ginibreFrameCoordinateSize_le_components _ he₀.le
        (hChart _ (hGood i (fun h => hi (Finset.mem_insert_of_mem h))))
      refine h.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hw₀.le).trans_eq ?_)
      field_simp
    let H₁ := (Real.exp C*H₀)*(1+(l n+1:ℝ))^2
    let m₁ := crossoverSpatialOrdinaryFullWeightedMass k (l n) (W' n) p (z' n)
      r ρ q H₁ C (crossoverShiftedWishartRadialEnergyWeight r A C)
    have hm₁ : m₁ ≠ ⊤ := ne_of_lt (hRad.trans_lt (ENNReal.mul_lt_top hC₂.lt_top ENNReal.ofReal_lt_top))
    have hAn' : (l n+1:ℝ)/(W' n:ℝ) ≤ H := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hWpos)).mpr
      exact hAn.trans (mul_le_mul_of_nonneg_left (by unfold W'; exact_mod_cast Nat.le_add_right _ _) hH.le)
    have hf := HS hLn (hbn.trans (Nat.le_succ _)) hWpos hAn' x E (z n) (D n) (a n) (ε n) r ρ q
      hSrc.1 hSrc.2.1 hr.le (min_le_right _ _) hρ.le hρn hSmall hD₀ hSrc.2.2.1
      hSrc.2.2.2 (U n x) (hUn x).1 (hUn x).2 hm₁
    have hj := HJac (show (1:ℝ) ≤ W n by exact_mod_cast hw₁) hAn x T hT
      (fun hi => HLast _ (hGood _ hi)) τ
    let T₁ := (2*((l n+1:ℝ)*(k+1:ℝ)))^p'
    have hT₁ : T₁ ≤ (2*H*(k+1:ℝ))^p'*(W n:ℝ)^p' := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ _
      have h := mul_le_mul_of_nonneg_right hAn (show 0 ≤ (k+1:ℝ) by positivity)
      linarith only [h,show 2*(H*(W n:ℝ)*(k+1:ℝ))=2*H*(k+1:ℝ)*W n by ring]
    have hW₁ : (W' n:ℝ)^d' ≤ (((p₀:ℝ)+1)^d')*(W n:ℝ)^d' := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ _
      unfold W'
      push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p₀)
        (sub_nonneg.mpr (show (1:ℝ) ≤ W n by exact_mod_cast hw₁))]
    have hPoly : (W n:ℝ)^p'*(W n:ℝ)^d' ≤ (W n:ℝ)^((d'+p')*T.card) := by
      rw [← pow_add,add_comm p' d']
      apply pow_le_pow_right₀ (by exact_mod_cast hw₁)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d'+p')
        (show 1 ≤ T.card from Finset.card_pos.mpr hT)
    have hf' := hf.trans (mul_le_mul' hj
      (mul_le_mul' (hRad.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hW₁)))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT₁ (Real.exp_nonneg _)))))
    have hTest :
        F n y = ENNReal.ofReal ((K₀*(W n:ℝ)^t)^T.card) *
          ENNReal.ofReal (Real.exp (C₀*∑ i∈T, crossoverPositiveDefectSiteCost
            (ginibreFrameCloseCoordinates y i))) *
          crossoverPositiveRetainedTransferMark E.card τ K s C
            (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E) := by
      let v := crossoverPositiveClosedHaarWeight (W' n:ℝ) 0 y
      have hv : v ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hv' : v ≠ ⊤ := ENNReal.ofReal_ne_top
      unfold F Q crossoverPositiveRetainedWeightedHaar crossoverPositiveDefectMarkedHaar
      dsimp only [T,E]
      rw [← Nat.cast_add]
      let P := ENNReal.ofReal ((K₀*(W n:ℝ)^t)^T.card)
      let B := ENNReal.ofReal (Real.exp (C₀*∑ i∈T,
        crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i)))
      let E₀ := crossoverPositiveRetainedTransferMark E.card τ K s C
        (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E)
      change (P*(B*v))*E₀/v = P*B*E₀
      rw [div_eq_mul_inv]
      calc
        _ = (P*B*E₀)*(v*v⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hv hv',mul_one]
    rw [hTest]
    let t₁ := 12*p
    let G := Real.exp (C₀*∑ i∈T, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i))
    let M := crossoverPositiveRetainedTransferMark E.card τ K s C
      (crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates y) E)
    have hConst : 0 ≤ C₃ := by unfold C₃ J₀; positivity
    have hKpow : 0 ≤ (K₀*(W n:ℝ)^t₁)^T.card := by positivity
    have hPack : C₃*(K₀*(W n:ℝ)^t₁)^T.card*((W n:ℝ)^p'*(W n:ℝ)^d') ≤
        C₃*(K₀*(W n:ℝ)^t)^T.card := by
      refine (mul_le_mul_of_nonneg_left hPoly (mul_nonneg hConst hKpow)).trans_eq ?_
      unfold t t₁
      rw [pow_add,← mul_assoc K₀,mul_pow,← pow_mul]
      ring
    refine hf'.trans ?_
    calc
      _ = C₂*(ENNReal.ofReal (C₃*(K₀*(W n:ℝ)^t₁)^T.card*((W n:ℝ)^p'*(W n:ℝ)^d')) *
        ENNReal.ofReal G*M) := by
        let P₀ := ((p₀:ℝ)+1)^d'
        let P₁ := (2*H*(k+1:ℝ))^p'
        let V₀ := (W n:ℝ)^d'
        let V₁ := (W n:ℝ)^p'
        let Kp := (K₀*(W n:ℝ)^t₁)^T.card
        change (ENNReal.ofReal (C₁*Kp)*ENNReal.ofReal G*M) *
          ((C₂*ENNReal.ofReal (P₀*V₀))*ENNReal.ofReal (J₀*(P₁*V₁))) =
            C₂*(ENNReal.ofReal (C₃*Kp*(V₁*V₀))*ENNReal.ofReal G*M)
        have hC₃ : ENNReal.ofReal C₃ = ENNReal.ofReal C₁*ENNReal.ofReal J₀*
            ENNReal.ofReal P₀*ENNReal.ofReal P₁ := by
          change ENNReal.ofReal (C₁*J₀*P₀*P₁) = _
          rw [ENNReal.ofReal_mul (by unfold J₀ P₀; positivity),
            ENNReal.ofReal_mul (by unfold J₀; positivity),ENNReal.ofReal_mul hC₁.le]
        have hProd : ENNReal.ofReal (C₃*Kp*(V₁*V₀)) =
            ENNReal.ofReal C₃*ENNReal.ofReal Kp*(ENNReal.ofReal V₁*ENNReal.ofReal V₀) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hConst hKpow),ENNReal.ofReal_mul hConst,
            ENNReal.ofReal_mul (show 0 ≤ V₁ by unfold V₁; positivity)]
        rw [hProd,hC₃]
        simp only [ENNReal.ofReal_mul hC₁.le,ENNReal.ofReal_mul (by unfold P₀; positivity : 0 ≤ P₀),
          ENNReal.ofReal_mul (by unfold J₀; positivity : 0 ≤ J₀),
          ENNReal.ofReal_mul (by unfold P₁; positivity : 0 ≤ P₁)]
        ac_rfl
      _ ≤ C₂*(ENNReal.ofReal (C₃*(K₀*(W n:ℝ)^t)^T.card)*ENNReal.ofReal G*M) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hPack) le_rfl) le_rfl)
      _ = _ := by
        unfold R G M
        rw [ENNReal.ofReal_mul hConst]
        ac_rfl
  have hT₀ : Measurable T₀ := (measurable_ginibreFrameSuccessiveClosure (l n) (k+1)).fst.comp
    measurable_ginibreFrameTangentFreeCoordinates
  have hI := setLIntegral_mono' (μ:=μ) (hT₀ (hS n)) hBound
  rw [lintegral_const_mul' _ _ hR,hN] at hI
  refine hI.trans ?_
  change R*((ginibreFrameTrueTangentMeasure k (l n) (W' n) 0 univ)⁻¹*g n) ≤ (R*m⁻¹)*g n
  rw [mul_assoc R m⁻¹ (g n)]
  exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.inv_le_inv.mpr hmn) le_rfl)

end NHBandPoisson
