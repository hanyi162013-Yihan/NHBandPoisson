module

public import CrossoverArcMarkedSeparationCalibration
public import NHBandPoisson.CrossoverArcSpatialBorderAlgebra

/-! Convert uniform bounds at an ordinary pin into the integrated
spatial moment bounds for the restriction trace. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal BigOperators Topology

namespace NHBandPoisson

variable {l k : ℕ}
local notation "L" => Fin (l+1)

theorem crossoverArcSpatialBorderMomentEnvelope_le_of_marked_bounds
    {E : Type*} [Fintype E] (f : ℝ→ℂ) (g : E→ℝ→ℂ)
    (δ : ℂ→L→ℂ) (α : ℂ→E→ℂ) (ω : ℂ→ℝ≥0∞)
    {B : ℝ} (R C : E→ℝ≥0∞) (hFin : (∑ j,R j*C j)≠⊤)
    (hα : ∀ z,ω z≠0 → ∀ j,‖α z j‖ₑ≤R j)
    (hδ : ∀ z,ω z≠0 → ∀ i,‖z-δ z i‖≤B)
    (hC : ∀ a : L→ℂ,(∀ i,‖a i‖≤B) → ∀ j,crossoverArcCenterMarkedBorderProduct k f (g j) a≤C j) :
    let m := l+(l+1)*k
    let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
    let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
    crossoverArcSpatialBorderMomentEnvelope h (Nat.add_comm 1 m) ε
      (fun z i ↦ ε*δ z i.1) (fun _ i ↦ f (quadraticRingSiteTime i.1))
      (fun z i ↦ ∑ j,α z j*g j (quadraticRingSiteTime i.1)) ω ≤
      (∫⁻ z : ℂ,ω z)*(∑ j,R j*C j) := by
  intro m h ε
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by
    unfold crossoverArcIntervalMicroscopicScale
    positivity)
  apply (crossoverArcSpatialBorderMomentEnvelope_le_integral_marked_sum h (Nat.add_comm 1 m) hε
    (fun z i ↦ ε*δ z i) (fun i ↦ f (quadraticRingSiteTime i))
    (fun j i ↦ g j (quadraticRingSiteTime i)) α ω).trans
  rw [← lintegral_mul_const' _ _ hFin]
  apply lintegral_mono
  intro z
  change ω z*(∑ j,‖α z j‖ₑ*crossoverArcSpatialMarkedBorderProduct h (Nat.add_comm 1 m) ε
    (fun i ↦ ε*z-ε*δ z i) (fun i ↦ f (quadraticRingSiteTime i))
    (fun i ↦ g j (quadraticRingSiteTime i))) ≤ ω z*(∑ j,R j*C j)
  by_cases hz : ω z=0
  · rw [hz,zero_mul,zero_mul]
  · refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul' (hα z hz j) ?_)
    have he : (fun i : L ↦ ε*z-ε*δ z i)=(fun i ↦ ε*(z-δ z i)) := by
      funext i
      rw [mul_sub]
    rw [he]
    exact hC (fun i ↦ z-δ z i) (hδ z hz) j

theorem eventually_crossoverArcCenterMarkedBorderProduct_le_one_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
    (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
    (gₙ bₙ : ℕ→ℝ→ℂ) (hgₙ : ∀ n t,‖gₙ n t‖≤1) (hbₙ : ∀ n t,‖bₙ n t‖≤1)
    (hDg : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (gₙ n) g) atTop (𝓝 0))
    (hDb : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (bₙ n) b) atTop (𝓝 0)) {B : ℝ} (hB : 0≤B) :
    ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      crossoverArcCenterMarkedBorderProduct (k n) (gₙ n) (bₙ n) a≤1 := by
  apply eventually_crossoverArcCenterMarkedBorderProduct_le_location_of_discrepancy hτ l k hl hk hLen hRatio
    g b hg hb hg₁ hb₁ hgc hbc gₙ bₙ hgₙ hbₙ hDg hDb 1 (by simp) (by simp) hB
  intro T Υ
  have hT : 0 < T := by exact_mod_cast (show (0:ℝ)<3*τ/2 by positivity)
  have hZero (g : ℝ→ℂ) : Υ g 0=0 := by simp [Υ,crossoverArcPalmLocationMoment]
  simp only [sub_self,hZero,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2),mul_zero,add_zero]
  have hG : Υ g 1≤1 := crossoverArcPalmLocationMoment_le_one hT (fun x ↦ hg₁ (crossoverRankOneMarkTime x)) (by simp)
  have hB : Υ b 1≤1 := crossoverArcPalmLocationMoment_le_one hT (fun x ↦ hb₁ (crossoverRankOneMarkTime x)) (by simp)
  have hG' := ENNReal.rpow_le_rpow hG (by norm_num : (0:ℝ)≤1/2)
  have hB' := ENNReal.rpow_le_rpow hB (by norm_num : (0:ℝ)≤1/2)
  rw [ENNReal.one_rpow] at hG' hB'
  have hPi : ENNReal.ofReal Real.pi⁻¹<1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact inv_lt_one_of_one_lt₀ (by linarith only [Real.pi_gt_three])
  exact ((mul_le_mul' le_rfl (mul_le_mul' hG' hB')).trans_eq (by rw [one_mul,mul_one])).trans_lt hPi

theorem eventually_crossoverArcCenterMarkedBorderProduct_le_one
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
    (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
    (_hg₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),g (quadraticRingSiteTime i)≠0)
    (_hb₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),b (quadraticRingSiteTime i)≠0) {B : ℝ} (hB : 0≤B) :
    ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
      crossoverArcCenterMarkedBorderProduct (k n) g b a≤1 :=
  eventually_crossoverArcCenterMarkedBorderProduct_le_one_of_discrepancy hτ l k hl hk hLen hRatio g b hg hb hg₁ hb₁ hgc hbc
    (fun _ ↦ g) (fun _ ↦ b) (fun _ ↦ hg₁) (fun _ ↦ hb₁) (by simp) (by simp) hB

private theorem crossoverWirtingerBar_eq_zero_of_outside_ball
    {f : ℂ→ℂ} {D : ℝ} (hD : ∀ z, D<‖z‖ → f z=0) {z : ℂ} (hz : D<‖z‖) :
    crossoverWirtingerBar f z=0 := by
  have hE : f=ᶠ[𝓝 z] fun _ ↦ 0 :=
    (continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds hz)).mono hD
  unfold crossoverWirtingerBar
  rw [hE.fderiv_eq (𝕜:=ℝ)]
  simp

set_option maxHeartbeats 11000000 in
theorem exists_crossoverArcRestrictionTrace_expectedComparison_of_marked_bounds :
    ∃ C ≥ (0:ℝ), ∀ {l k : ℕ} {E : Type*} [Fintype E]
      (U V : Finset (Site (1+k) (l+1))) (hVU : V⊆U)
      (h : Fin (l+1)→ℂ) {K D J₀ e : ℝ} (hK : 0≤K) (hD : 0≤D) (hJ : 2≤J₀) (he : 0≤e)
      (hh : ∀ i,‖h i‖≤K) (η g r : ℝ→ℂ) (b : E→ℝ→ℂ) (c : E→ℂ) (hc : ∀ j,‖c j‖≤K)
      {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) (hOutside : ∀ z, D<‖z‖ → f z=0),
      let x (i : Site (1+k) (l+1)) := quadraticRingSiteTime i.1
      let H (i : Site (1+k) (l+1)) := h i.1
      let ξ (i : Site (1+k) (l+1)) := η (x i)
      let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
      (∀ i∉V,ξ i=0) →
      (∀ s i,crossoverArcRestrictionWeight U V s i=g (x i)-s*r (x i)) →
      (∀ z i,(H i-z)*crossoverArcRestrictionWeightSlope U V i=
        ∑ j,(z-c j)*b j (x i)) →
      (∀ a : Fin (l+1)→ℂ, (∀ i,‖a i‖≤(D+K)*(1+2*J₀)) →
        crossoverArcCenterMarkedBorderProduct k η g a≤1 ∧
        crossoverArcCenterMarkedBorderProduct k η r a≤ENNReal.ofReal e ∧
        ∀ j,crossoverArcCenterMarkedBorderProduct k η (b j) a≤ENNReal.ofReal e) →
      (∫⁻ X,ENNReal.ofReal (Real.pi*‖crossoverArcRestrictionTrace U V X H ξ ε 0 f 1-
        crossoverArcRestrictionTrace U V X H ξ ε 0 f 0‖) ∂matrixLaw (1+k) (l+1))≤
        ENNReal.ofReal ((∫ z : ℂ,‖crossoverWirtingerBar f z‖)*
          ((Fintype.card E:ℝ)*(D+K)*e)*(14*Real.pi+4*Real.pi*Real.log J₀) +
          C*(∫ z : ℂ,‖f z‖)*(1/J₀+2*e)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨C,hC,hComp⟩ := exists_crossoverArcRestrictionTrace_expectedComparison_of_spatialBorders
  refine ⟨C,hC,?_⟩
  intro l k E _ U V hVU h K D J₀ e hK hD hJ he hh η g r b c hc f hf hOutside x H ξ ε hξ hWeight hVelocity hMom
  let m := l+(l+1)*k
  let hh' : (l+1)*(1+k)=m+1 := by unfold m; ring
  let P := (∫ z : ℂ,‖f z‖)
  let Q := (∫ z : ℂ,‖crossoverWirtingerBar f z‖)
  let A := Q*((Fintype.card E:ℝ)*(D+K)*e)
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) D)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun ht ↦ hz (hOutside z ht)
  have hfdc : HasCompactSupport (crossoverWirtingerBar f) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) D)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun ht ↦ hz (crossoverWirtingerBar_eq_zero_of_outside_ball hOutside ht)
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  have hP : 0≤P := integral_nonneg fun _ ↦ norm_nonneg _
  have hQ : 0≤Q := integral_nonneg fun _ ↦ norm_nonneg _
  have hA : 0≤A := by unfold A; positivity
  have hPI : (∫⁻ z : ℂ,ENNReal.ofReal ‖f z‖)=ENNReal.ofReal P :=
    (ofReal_integral_eq_lintegral_ofReal
      ((hf.continuous.integrable_of_hasCompactSupport hfc).norm)
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  have hQI : (∫⁻ z : ℂ,ENNReal.ofReal ‖crossoverWirtingerBar f z‖)=ENNReal.ofReal Q :=
    (ofReal_integral_eq_lintegral_ofReal
      (((crossoverWirtingerBar_continuous hf).integrable_of_hasCompactSupport hfdc).norm)
      (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  refine hComp hh' (Nat.add_comm 1 m) U V hVU H ξ hξ hε 0 hJ hA hP he hf hfc ?_ ?_
  all_goals intro s hs
  all_goals
    let δ (z : ℂ) (i : Fin (l+1)) := h i*crossoverArcRestrictionWeight U V s (i,0)+
      z*(1-crossoverArcRestrictionWeight U V s (i,0))
    have hδ : crossoverArcOrdinaryPinOffset U V H ξ ε s 0=
        fun z i ↦ ε*(H i*crossoverArcRestrictionWeight U V s i+z*(1-crossoverArcRestrictionWeight U V s i)) := by
      funext z i
      simp [crossoverArcOrdinaryPinOffset]
    have hs' : ‖s‖≤2*J₀ := by
      rw [mem_ball,dist_zero_right] at hs
      exact hs.le
    have hPB {z : ℂ} (hz : ‖z‖≤D) (i : Fin (l+1)) : ‖z-δ z i‖≤(D+K)*(1+2*J₀) := by
      have hG : ‖crossoverArcRestrictionWeight U V s (i,0)‖≤1+2*J₀ := by
        unfold crossoverArcRestrictionWeight
        split_ifs
        · rw [norm_one]; linarith
        · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hs'])
        · rw [norm_zero]; linarith
      unfold δ
      rw [show ∀ z h G : ℂ,z-(h*G+z*(1-G))=(z-h)*G by intros; ring,norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add hz (hh i))) hG
        (norm_nonneg _) (by positivity)
  -- All sites within a block have the same pencil weight for block supports.
  all_goals
    have hδ' (hSite : ∀ i : Site (1+k) (l+1),
          crossoverArcRestrictionWeight U V s i=crossoverArcRestrictionWeight U V s (i.1,0)) :
        crossoverArcOrdinaryPinOffset U V H ξ ε s 0=fun z i ↦ ε*δ z i.1 := by
      rw [hδ]
      funext z i
      change ε*(h i.1*crossoverArcRestrictionWeight U V s i+
        z*(1-crossoverArcRestrictionWeight U V s i))=ε*δ z i.1
      rw [hSite i]
    have hSite (i : Site (1+k) (l+1)) :
        crossoverArcRestrictionWeight U V s i=crossoverArcRestrictionWeight U V s (i.1,0) := by
      rw [hWeight s i,hWeight s (i.1,0)]
    dsimp only
    rw [hδ' hSite]
  · let α (z : ℂ) (j : E) := z-c j
    let G (j : E) := ENNReal.ofReal e
    let R (_ : E) := ENNReal.ofReal (D+K)
    have hFin : (∑ j,R j*G j)≠⊤ :=
      ENNReal.sum_ne_top.mpr (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hz (z : ℂ) (hz : ENNReal.ofReal ‖crossoverWirtingerBar f z‖≠0) : ‖z‖≤D := by
      by_contra! hn
      exact hz (by simp [crossoverWirtingerBar_eq_zero_of_outside_ball hOutside hn])
    simp_rw [hVelocity]
    refine (crossoverArcSpatialBorderMomentEnvelope_le_of_marked_bounds (k:=k) η b δ α _ R G hFin
      (fun z hz' j ↦ ?_) (fun z hz' i ↦ hPB (hz z hz') i)
      (fun a ha j ↦ (hMom a ha).2.2 j)).trans_eq ?_
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (hz z hz') (hc j)))
    rw [hQI]
    have hEach : R = fun _ ↦ ENNReal.ofReal (D+K) := rfl
    have hSum : (∑ j,R j*G j)=ENNReal.ofReal ((Fintype.card E:ℝ)*(D+K)*e) := by
      simp only [hEach,G,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc]
    rw [hSum,← ENNReal.ofReal_mul hQ]
  · let b₀ (i : Bool) := if i then r else g
    let α (_ : ℂ) (j : Bool) := if j then -s else 1
    let R (j : Bool) : ℝ≥0∞ := if j then ENNReal.ofReal ‖s‖ else 1
    let G (j : Bool) : ℝ≥0∞ := if j then ENNReal.ofReal e else 1
    have hFin : (∑ j,R j*G j)≠⊤ := by rw [Fintype.sum_bool]; simp [R,G,ENNReal.add_ne_top,ENNReal.mul_ne_top]
    have hz (z : ℂ) (hz : ENNReal.ofReal ‖f z‖≠0) : ‖z‖≤D := by
      by_contra! hn
      exact hz (by simp [hOutside z hn])
    have heq : (fun _ : ℂ ↦ crossoverArcRestrictionWeight U V s)=
        fun z i ↦ ∑ j : Bool,α z j*b₀ j (x i) := by
      funext z i
      rw [Fintype.sum_bool,hWeight s i]
      simp only [α,b₀,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_mul]
      ring
    rw [heq]
    refine (crossoverArcSpatialBorderMomentEnvelope_le_of_marked_bounds (k:=k) η b₀ δ α _ R G hFin
      (fun _ _ j ↦ ?_) (fun z hz' i ↦ hPB (hz z hz') i)
      (fun a ha j ↦ ?_)).trans_eq ?_
    · cases j <;> simp [α,R,ofReal_norm]
    · cases j
      · exact (hMom a ha).1
      · exact (hMom a ha).2.1
    rw [hPI]
    have hSum : (∑ j,R j*G j)=ENNReal.ofReal (1+‖s‖*e) := by
      rw [Fintype.sum_bool]
      simp only [R,G,Bool.false_eq_true,ite_true,ite_false,mul_one]
      rw [← ENNReal.ofReal_mul (norm_nonneg _),add_comm,← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (mul_nonneg (norm_nonneg _) he)]
    rw [hSum,← ENNReal.ofReal_mul hP]

end NHBandPoisson
