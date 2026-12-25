module

public import NHBandPoisson.CrossoverBulkContourSectorMajorant
public import NHBandPoisson.CrossoverBulkRectangularSectorSum
public import NHBandPoisson.CrossoverSpatialPhysicalPinMeasurability

/-! The actual spatial determinant in one contour term has the
positive-frame factor, the strict-source reserve, and the bulk angular
weight in a common normalization. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => F[k]×F[k]
local notation "N[" k "," l "]" => Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)

private theorem measurable_crossoverBulkFixedSpatialFactor {k l : ℕ} (z : F[k]→ℂ)
    (T : J[l]→M[k]) (a : J[l]→ℂ) (ε : ℝ) (Q : Matrix (J[l]×F[k]) F[k] ℂ)
    (U : N[k,l]) (Y : J[l]→ComplexUnitary F[k]) :
    Measurable (fun R : J[l]→M[k] ↦ ginibreRingSpatialSpecialRadialFactor z T a ε Q U R Y) := by
  let pack (R : J[l]→M[k]) := ((Q,U),(T,(R,Y)))
  have hp : Measurable pack := measurable_const.prodMk
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have h := (measurable_ginibreRingSpatialSpecialRadialFactor_joint (k:=k) (l:=l) z a ε).comp hp
  simpa only [Function.comp_def,pack] using h

set_option maxHeartbeats 4200000 in
theorem exists_crossoverBulkPhysicalContourSector_le (k : ℕ)
    {δ H V B₀ Hρ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H)
    (hV : 0≤V) (hB₀ : 0≤B₀) (hHρ : 0≤Hρ) :
    ∃ r C H₀ c q₀ ρ₀ G σ : ℝ, 0<r ∧ 0<C ∧ 1≤H₀ ∧
      0<c ∧ c≤δ/36 ∧ 0<q₀ ∧ 0<ρ₀ ∧ 0≤G ∧ 0<σ ∧
    ∀ {τ θ : ℝ}, 0≤τ → 0<θ →
      ∃ b : ℕ, 0<b ∧ ∃ K A P Q : ℝ, 0≤K ∧ 0<A ∧ 0<P ∧ 0<Q ∧
      ∀ᶠ n : ℕ in atTop, ∀ {l : ℕ}, 3≤l+1 → b≤l+1 →
      Real.pi/(l+1:ℝ)≤r/4 → (l+1:ℝ)/(k+1+n:ℕ)≤H →
      ∀ (x : X[k,l]) (T : Finset J[l]),
      (∀ i∉T,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r/8) →
      ∀ (s : ℂ),δ≤1-‖s‖^2 →
      ∀ (d : F[k]→ℂ) (Y : J[l]→ComplexUnitary F[k]) (D D₀ : Finset J[l]),
      ‖d‖≤V → (Matrix.diagonal d).trace=0 →
      (∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q₀) →
      ∀ (ε e ρ : ℝ), 0≤ε → 0≤e → e^2≤1-δ/2 → e≤‖s‖+V*ε →
        (((k+1)+n:ℕ):ℝ)*ε≤B₀ → (((k+1)+n:ℕ):ℝ)*(l+1:ℝ)*ε^2≤1 →
        0≤ρ → ρ≤ρ₀ → V*ε≤ρ → (l+1:ℝ)*ρ≤Hρ →
      let z (i : F[k]) := s+(ε:ℂ)*d i
      (∀ i,‖z i‖≤e) →
      ∀ (B : M[k]) (U : N[k,l]), Uᴴ*U=1 →
      let V₀ := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U*Uᴴ+V₀*V₀ᴴ=1 →
      let a := crossoverCompactDamagedPairSet D
      let g := Finset.univ \ a
      D₀⊆g →
      let w : ℝ := (k+1+n:ℕ)
      let q := ‖s‖^2
      let p := Fintype.card (P[k]⊕P[k])
      let Δ := (ginibreTangentFourierDeterminant l q : ℂ)^Fintype.card P[k]
      let f (R : J[l]→M[k]) := ginibreRingSpatialSpecialRadialFactor z
        (fun _ => s • (1:M[k])+(ε:ℂ) • B) 0 ε V₀ U R Y
      let M₁ := ginibreRingSpatialResidualBySite V₀ B (Matrix.diagonal d) 0 ε
      let F₀ := ‖(ginibreFramePhysicalJacobian x)^(k+1)‖*crossoverSpatialPositiveRetainedFactor x T τ K C H₀
      let S₀ := (ginibreWishartTiltMass w (k+1) n)^(l+1)*
        ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*q*(l+1:ℝ)))
      (∀ i∈g,IsUnit (ginibreRingAngularLower Y i).det) ∧
      ‖crossoverBulkMixedContourSector w n z Y g D₀ f / Δ‖ₑ ≤
        S₀ * ENNReal.ofReal (F₀*Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))) *
        ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight a n q c Y*Real.exp (G*∑ i,ginibreRingAngularGap Y i)) *
        ENNReal.ofReal (A*(P*w^(4*p))^D.card*(Q*w^p*Real.exp (-σ*w))^D₀.card) := by
  obtain ⟨r,C,A₀,H₀,hr,hC,hA₀,hH₀,HS⟩ := exists_crossoverBulkSplitDeterminantEnvelope_le k hδ
  let rR := min r (δ/2)
  have hrR : 0<rR := lt_min hr (half_pos hδ)
  have hrRq : rR≤1-(1-δ/2) := (min_le_right _ _).trans_eq (by ring)
  let p := Fintype.card (P[k]⊕P[k])
  obtain ⟨W₀,q₁,ρ₀,c,C₁,K₁,L₀,T₀,β,C₂,σ,hq₁,hρ₀,hc,hcδ,hC₁,hK₁,hL₀,hT₀,hβ,hC₂,hσ,HCont⟩ :=
    exists_crossoverBulkContourSectorMajorant_le k p hrR hA₀ hC.le (H:=H)
      hrRq (by linarith only [hδ₁]) (by linarith only [hδ]) hV hB₀
  let q₀ := min q₁ ((r/4)^2)
  have hq₀ : 0<q₀ := lt_min hq₁ (sq_pos_of_pos (by positivity))
  refine ⟨r,C,H₀,c,q₀,ρ₀,C+C₁,σ,hr,hC,hH₀,hc,
    by linarith only [hcδ,hδ],hq₀,hρ₀,by positivity,hσ,?_⟩
  intro τ θ hτ hθ
  obtain ⟨b,hb,K,hK,HSplit⟩ := HS hτ hθ
  let v₀ := max 1 (Real.exp C*H₀*H)
  let P₀ := Real.exp L₀*(v₀*K₁)^p
  let P₁ := (v₀*(2+rR))^p
  let P := Real.exp C₁*(P₀*P₁)^2
  let Q := C₂*P₀
  let A := C₁*Real.exp (C₁+C₁*Hρ+1)
  have hv₀ : 1≤v₀ := le_max_left _ _
  have hP₀ : 1≤P₀ := by
    unfold P₀
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hL₀)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hv₀ hK₁))
  have hP₁ : 1≤P₁ := by
    unfold P₁
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hv₀ (by linarith only [hrR]))
  refine ⟨b,hb,K,A,P,Q,hK,by unfold A; positivity,
    by unfold P; positivity [zero_lt_one.trans_le hP₀,zero_lt_one.trans_le hP₁],
    by unfold Q; positivity [zero_lt_one.trans_le hP₀],?_⟩
  have hSum := eventually_crossoverBulkRectangularSectorSum_le hH.le hT₀.le hβ hP₀ p
  have hWide : Tendsto (fun n : ℕ ↦ ((k+1+n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n _) tendsto_id)
  filter_upwards [hWide.eventually hSum,eventually_ge_atTop W₀] with n hSum hW l hL hbl hπ hAspect
  intro x T hx s hs d Y D D₀ hd hTrace hStep ε e ρ hε he heq he' hε₁ hε₂ hρ hρ₀' hρε hLρ
    z hz B U hU V₀ hV a g hD₀ w q p' Δ f M₁ F₀ S₀
  classical
  let v := Real.exp C*(H₀*(l+1:ℝ))
  let gap := ∑ i,ginibreRingAngularGap Y i
  let vA := (v*(2+rR))^p
  let F₁ := F₀*Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq M₁))
  let M₀ := ENNReal.ofReal (F₁*Real.exp (C*gap)*vA^(2*D.card))
  let f₀ (R : J[l]→M[k]) := f R/Δ
  have hdia : Matrix.diagonal z=s • (1:M[k])+(ε:ℂ) • Matrix.diagonal d := by
    ext i j
    by_cases h : i=j <;> simp [h,z]
  have hv : 1≤v := by
    unfold v
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hC.le)
      (one_le_mul_of_one_le_of_one_le hH₀ (le_add_of_nonneg_left (Nat.cast_nonneg l)))
  have hvA : 1≤vA :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hv (by linarith only [hrR]))
  have hStep₁ (i : J[l]) (hi : i∉D) := (hStep i hi).trans_le (min_le_left _ _)
  have hM (R : J[l]→M[k]) : ‖f₀ R‖ₑ ≤
      M₀*crossoverBulkRadialDeterminantWeight rR A₀ C v p (fun i ↦ R i+q • (1:M[k])) := by
    let R' (i : J[l]) := R i+q • (1:M[k])
    have h := HSplit hL hbl x T hx s hs z R' Y B (Matrix.diagonal d) 0 ε rR (r/4)
      hdia hrR.le (min_le_left _ _) (by positivity) (by linarith only [hπ]) U hU hV
    have hRead : (fun i ↦ R' i-(‖s‖^2:ℝ) • (1:M[k]))=R := by
      funext i
      exact add_sub_cancel_right _ _
    rw [hRead] at h
    have hArg : (fun i : J[l] ↦ s • (1:M[k])+(ε:ℂ) • (B-(0:J[l]→ℂ) i • 1)) =
        (fun _ ↦ s • (1:M[k])+(ε:ℂ) • B) := by simp
    rw [hArg] at h
    have hCount := card_crossoverAngularRadiusDefectSites_le_of_step_sector Y
      (show 0≤r/4 by positivity) (min_le_right _ _) D hStep
    refine h.trans (mul_le_mul' ?_ le_rfl)
    apply ENNReal.ofReal_le_ofReal
    have hF₁ : 0≤F₁ := by unfold F₁ F₀ crossoverSpatialPositiveRetainedFactor; positivity [zero_le_one.trans hH₀]
    change F₁*Real.exp (C*gap)*vA^(crossoverAngularRadiusDefectSites (r/4) Y).card ≤ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hvA hCount) (by positivity)
  have hf₀ : Measurable f₀ :=
    (measurable_crossoverBulkFixedSpatialFactor z _ 0 ε V₀ U Y).div_const Δ
  have hs' : ‖s‖^2≤1-δ/2 := by linarith only [hs,hδ]
  obtain ⟨hUnits,hNorm⟩ := HCont hL (hW.trans (Nat.le_add_left n _)) hAspect s d Y D D₀ ε e ρ v hs' hd hTrace hStep₁
    hε he heq he' hε₁ hε₂ hρ hρ₀' hρε hv hz hD₀ f₀ hf₀ M₀ ENNReal.ofReal_ne_top hM
  refine ⟨hUnits,?_⟩
  rw [crossoverBulkMixedContourSector_div]
  refine hNorm.trans ?_
  let J₀ := crossoverBulkOrdinaryIntactAngularWeight a n q c Y
  have hJ : 0≤J₀ := by
    unfold J₀ crossoverBulkOrdinaryIntactAngularWeight
    refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ?_) (Real.exp_nonneg _)
    unfold crossoverBulkOrdinaryAngularSiteWeight
    positivity
  have hw : 0<w := by unfold w; positivity
  have hAspect₀ : (l+1:ℝ)≤H*w := (div_le_iff₀ hw).mp hAspect
  have hvw : v≤v₀*w := by
    have h := mul_le_mul_of_nonneg_left hAspect₀
      (show 0≤Real.exp C*H₀ by positivity [zero_le_one.trans hH₀])
    calc
      v = (Real.exp C*H₀)*(l+1:ℝ) := by unfold v; ring
      _ ≤ (Real.exp C*H₀)*(H*w) := h
      _ = (Real.exp C*H₀*H)*w := by ring
      _ ≤ v₀*w := mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le
  have hPrice : Real.exp L₀*(v*K₁)^p≤P₀*w^p := by
    unfold P₀
    rw [mul_assoc (Real.exp L₀),← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [zero_le_one.trans hK₁]) ?_ _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hvw (zero_le_one.trans hK₁)).trans_eq (by ring)
  have hBase : 1≤Real.exp L₀*(v*K₁)^p := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr hL₀) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hv hK₁))
  have hS := hSum (by exact_mod_cast hAspect₀) a D₀ hBase hPrice
  have hS' : (∑ E : Finset J[l],ENNReal.ofReal
      ((Real.exp L₀*(v*K₁)^p)^(a∪D₀∪E).card*(T₀*Real.exp (-β*w))^E.card)) ≤
        ENNReal.ofReal ((P₀*w^p)^(2*D.card+D₀.card)*Real.exp 1) := by
    refine hS.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)))
    have hW₁ : 1≤w := by unfold w; exact_mod_cast (show 1≤k+1+n by omega)
    exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hP₀ (one_le_pow₀ hW₁))
      (Nat.add_le_add_right (card_crossoverCompactDamagedPairSet_le D) _)
  have hAngle : vA^(2*D.card)≤(P₁*w^p)^(2*D.card) := by
    apply pow_le_pow_left₀ (zero_le_one.trans hvA)
    unfold vA P₁
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_right hvw (show 0≤2+rR by positivity)
    exact h.trans_eq (by ring)
  let expG := Real.exp ((C+C₁)*gap)
  have hGexp : Real.exp (C*gap)*Real.exp (C₁*(1+(D.card:ℝ))+C₁*gap+C₁*((l+1:ℝ)*ρ)) ≤
      expG*(Real.exp (C₁+C₁*Hρ))*(Real.exp C₁)^D.card := by
    unfold expG
    rw [← Real.exp_add (C*gap),← Real.exp_nat_mul,
      ← Real.exp_add ((C+C₁)*gap) (C₁+C₁*Hρ),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hLρ hC₁.le
    linarith only [hh]
  have hF₁ : 0≤F₁ := by unfold F₁ F₀ crossoverSpatialPositiveRetainedFactor; positivity [zero_le_one.trans hH₀]
  let u := J₀*Real.exp (C₁*(1+(D.card:ℝ))+C₁*gap+C₁*((l+1:ℝ)*ρ))
  let m := F₁*Real.exp (C*gap)*vA^(2*D.card)
  let b₁ := C₂*Real.exp (-σ*w)
  let b₂ := (P₀*w^p)^(2*D.card+D₀.card)*Real.exp 1
  let bound := A*(P*w^(4*p))^D.card*(Q*w^p*Real.exp (-σ*w))^D₀.card
  let Y₁ := J₀*expG
  have hu : 0≤u := mul_nonneg hJ (Real.exp_nonneg _)
  have hm : 0≤m := by unfold m; positivity [zero_le_one.trans hvA]
  have hb₁ : 0≤b₁ := by unfold b₁; positivity
  have hb₂ : 0≤b₂ := by unfold b₂; positivity [zero_le_one.trans hP₀]
  have hy₁ : 0≤Y₁ := mul_nonneg hJ (Real.exp_nonneg _)
  have hWeights : u*m*C₁*b₁^D₀.card*b₂ ≤ F₁*Y₁*bound := by
    let a₁ := Real.exp (C₁*(1+(D.card:ℝ))+C₁*gap+C₁*((l+1:ℝ)*ρ))
    let a₂ := expG*Real.exp (C₁+C₁*Hρ)*(Real.exp C₁)^D.card
    let t₁ := (P₁*w^p)^(2*D.card)
    have h₁ : 0≤J₀*F₁*C₁ := by positivity
    have h₂ : 0≤b₁^D₀.card*b₂ := by positivity
    have h₃ : 0≤t₁ := by unfold t₁; positivity [zero_le_one.trans hP₁]
    have hAweight : (Real.exp C₁)^D.card*(P₁*w^p)^(2*D.card)*(P₀*w^p)^(2*D.card) =
        (P*w^(4*p))^D.card := by
      rw [pow_mul (P₁*w^p),pow_mul (P₀*w^p),← mul_pow,← mul_pow]
      congr 1
      unfold P
      rw [show 4*p=p*4 by omega,pow_mul w]
      ring
    have hDweight : b₁^D₀.card*(P₀*w^p)^D₀.card =
        (Q*w^p*Real.exp (-σ*w))^D₀.card := by
      rw [← mul_pow]
      congr 1
      unfold b₁ Q
      ring
    calc
      _ = J₀*F₁*C₁*(Real.exp (C*gap)*a₁*vA^(2*D.card))*(b₁^D₀.card*b₂) := by
        unfold u m a₁
        ring
      _ ≤ J₀*F₁*C₁*(a₂*t₁)*(b₁^D₀.card*b₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hGexp hAngle (pow_nonneg (zero_le_one.trans hvA) _) (by unfold a₂; positivity)) h₁) h₂
      _ = F₁*Y₁*(C₁*(Real.exp (C₁+C₁*Hρ)*Real.exp 1))*
          ((Real.exp C₁)^D.card*(P₁*w^p)^(2*D.card)*(P₀*w^p)^(2*D.card))*
          (b₁^D₀.card*(P₀*w^p)^D₀.card) := by
        unfold a₂ t₁ b₂ Y₁
        rw [pow_add]
        ring
      _ = _ := by
        rw [hAweight,hDweight,← Real.exp_add]
        unfold bound A
        ring
  refine (mul_le_mul' (a:=S₀*ENNReal.ofReal u) le_rfl
    (mul_le_mul' le_rfl hS')).trans ?_
  change S₀*ENNReal.ofReal u*(ENNReal.ofReal m*ENNReal.ofReal C₁*(ENNReal.ofReal b₁)^D₀.card*
    ENNReal.ofReal b₂) ≤ S₀*ENNReal.ofReal F₁*ENNReal.ofReal Y₁*ENNReal.ofReal bound
  rw [← ENNReal.ofReal_pow hb₁,mul_assoc S₀ (ENNReal.ofReal u),
    mul_assoc S₀ (ENNReal.ofReal F₁),mul_assoc S₀]
  apply mul_le_mul' le_rfl
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul hu,← ENNReal.ofReal_mul (mul_nonneg hu hm),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hu hm) hC₁.le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hu hm) hC₁.le) (pow_nonneg hb₁ _)),
    ← ENNReal.ofReal_mul hF₁,← ENNReal.ofReal_mul (mul_nonneg hF₁ hy₁)]
  exact ENNReal.ofReal_le_ofReal hWeights

end NHBandPoisson
