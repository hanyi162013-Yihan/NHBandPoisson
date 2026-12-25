module

public import NHBandPoisson.GinibreMicroscopicSourceScale
public import NHBandPoisson.GinibreMicroscopicSourceEnergyEnvelope
public import NHBandPoisson.GinibreMicroscopicSourceHeatMoments
public import NHBandPoisson.GinibreMicroscopicOrbitalHeatMean

/-! Microscopic sources in the original heights, reconstructed from the
nonlinear heat chart, have a frozen orbital term and a small remainder. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

/-- The marked trace exponent after subtracting the unmarked exponent and the
spatially constant linear source. -/
def ginibreCenteredMicroscopicTrace {k l : ℕ} (a : ℂ) (v : Fin k → ℂ) (W : ℝ)
    (Y : Fin (l+1) → G[k]) : ℂ :=
  let N := W*(l+1:ℝ)
  let z (j : Fin k) := a+((Real.sqrt N)⁻¹:ℝ)*v j
  let d := (Matrix.diagonal v).trace
  (W:ℂ)*(∑ i, ((ginibreRingRadialShift z Y i).trace -
    (‖a‖^2:ℝ) • ((ginibreRingRadialAngularFactor Y i)⁻¹).trace)) -
    (Real.sqrt N:ℂ)*(star a*d+a*star d)

set_option maxHeartbeats 9000000 in
theorem exists_ginibreMicroscopicSource_heat_comparison_uniform (k : ℕ) (hk : 0<k)
    {qMax A P aMax vMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hA : 0<A) (hP : 0<P)
    (haMax : 0≤aMax) (hvMax : 0≤vMax) :
    ∃ R s : ℝ, 0<R ∧ 0<s ∧ ∀ b D : ℝ, 0≤b → b<1 → 0<D →
      ∃ T η C : ℝ, 0<T ∧ 0<η ∧ 0<C ∧
      ∀ (a : ℂ) (v : Fin k → ℂ), ‖a‖≤aMax → ‖v‖≤vMax →
      ∀ τ W : ℝ, 0<τ → 0<W → τ≤A/W →
      ∀ l : ℕ, 3≤l+1 → (l+1:ℝ)*τ≤T → (l+1:ℝ)/W≤η →
      ∀ q ∈ Icc (0:ℝ) qMax, ∀ ε : ℝ, ∀ ζ : G[k] → M[k], Measurable ζ →
      (∀ y, (ζ y).IsHermitian ∧ ‖ζ y‖≤s) →
      (∀ y, ginibreAngularStepEnergy y<ε → ginibreMatrixExponential (Complex.I • ζ y)=y.val) →
      (∀ y, ε≤ginibreAngularStepEnergy y → ζ y=0) →
      let Ω := Fin (l+1) → G[k]
      let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
      let ν := ginibreSpectralHeatBridge k τ l
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∀ ξ : Ω → Fin (l+1) → M[k], Measurable ξ →
      ∀ hHerm : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ‖ξ x i‖≤R) →
      (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) →
      (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      ∀ U₀ : G[k],
      let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
      let F (x : Ω) := ginibreCenteredMicroscopicTrace a v W (ginibreClosedHeightReadout U₀ (γ x)) -
        ginibreOrbitalTrace (Matrix.diagonal v) U₀
      Measurable γ ∧ (∀ᵐ x ∂ν.restrict S, ginibreOrderedFinProduct (γ x)=1) ∧
      (∫⁻ x in S, ENNReal.ofReal (‖F x‖^2) ∂ν)≤ENNReal.ofReal (C*((l+1:ℝ)/W)) ∧
      (∫⁻ x in S, ENNReal.ofReal (Real.exp (P*‖F x‖)) ∂ν)≤ENNReal.ofReal C := by
  obtain ⟨r,s,hr,hs,hPrefix⟩ := exists_ginibreHeatChart_original_prefixes_le k hk hq₀ hq₁
  obtain ⟨δ,B,hδ,hB,hSource⟩ := exists_norm_ginibreMicroscopicSource_remainder_le_uniform (k:=k) hk haMax hvMax
  let R := min r δ
  let s₀ := min s (Real.pi/((k:ℝ)+1))
  let m := (k:ℝ)*(Real.pi/2)
  have hs₀ : 0<s₀ := lt_min hs (by positivity)
  refine ⟨R,s₀,lt_min hr hδ,hs₀,fun b D hb hb₁ hD ↦ ?_⟩
  obtain ⟨T₁,C₁,hT₁,hC₁,hPre⟩ := hPrefix b D hb hb₁ hD
  let J := (D/(1-b))*m
  let K := J^2*A+J*Real.sqrt A
  have hK : 0<B*K := by
    have hJ : 0<J := by unfold J m; positivity
    unfold K
    positivity
  obtain ⟨T₂,η,C₂,hT₂,hη,hC₂,hMom⟩ := exists_ginibreMicroscopicSourceHeatMoments k hk hK hP
  let H := 2*(k:ℝ)^4*vMax^2
  let C := 2*(2*C₂^2*C₂+H^2*C₁*A)+Real.exp (P*H)*C₂
  have hC : 0<C := by unfold C; positivity
  refine ⟨min T₁ T₂,η,C,lt_min hT₁ hT₂,hη,hC,?_⟩
  intro a v ha hv τ W hτ hW hτA l hl hSmall hWidth q hq ε ζ hζ hz hExp hZero
    Ω S ν p β₀ β₁ ξ hξ hHerm hR hTrans hMem U₀ γ F
  let V := Matrix.diagonal v
  have hH : ginibreOrbitalDriftBound V≤H := ginibreOrbitalDriftBound_diagonal_le v hv
  have hH₀ : 0≤ginibreOrbitalDriftBound V := by unfold ginibreOrbitalDriftBound; positivity
  have hl' : 1≤l := by omega
  have hz' (y : G[k]) : (ζ y).IsHermitian ∧ ‖ζ y‖≤s :=
    ⟨(hz y).1,(hz y).2.trans (min_le_left _ _)⟩
  obtain ⟨hγ,hClosed,hPre'⟩ := hPre τ hτ l hl' (hSmall.trans (min_le_left _ _)) q hq
    ε ζ hζ hz' hExp hZero ξ hξ hHerm (fun x i ↦ (hR x i).trans (min_le_left _ _)) hTrans hMem
  let Y (x : Ω) := ginibreClosedHeightReadout U₀ (γ x)
  let g (x : Ω) := ginibreOrbitalHeightAverage V U₀ (γ x)-ginibreOrbitalTrace V U₀
  let E : Set Ω := {x ∈ S | ginibreOrderedFinProduct (γ x)=1}
  let f := E.indicator (fun x ↦ ginibreCenteredMicroscopicTrace a v W (Y x) -
    ginibreOrbitalHeightAverage V U₀ (γ x))
  let L := (l+1:ℝ)
  let Q (x : Ω) := (∑ i, ginibreAngularStepEnergy (x i))/(L*τ)
  have hL : 0<L := by unfold L; positivity
  have hQ (x : Ω) : 0≤Q x :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ ginibreAngularStepEnergy_nonneg (x i)) (by positivity)
  have hS : MeasurableSet S := by
    have he : S=⋂ i : Fin (l+1), {x : Ω | ginibreAngularStepEnergy (x i)<ε} := by
      ext x
      simp [S]
    rw [he]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const)
  have hζNorm (y : G[k]) : ‖ζ y‖≤m*Real.sqrt (ginibreAngularStepEnergy y) := by
    by_cases hy : ginibreAngularStepEnergy y<ε
    · have hc : (k:ℝ)*‖ζ y‖≤Real.pi := by
        calc
          _ ≤ (k:ℝ)*(Real.pi/((k:ℝ)+1)) :=
            mul_le_mul_of_nonneg_left ((hz y).2.trans (min_le_right _ _)) (by positivity)
          _ ≤ _ := by
            rw [← mul_div_assoc]
            apply (div_le_iff₀ (show 0<(k:ℝ)+1 by positivity)).mpr
            linarith only [Real.pi_pos]
      have hHS : ginibreHilbertSchmidtSq (ζ y)≤Real.pi^2 := by
        calc
          _ ≤ (k:ℝ)^2*‖ζ y‖^2 := ginibreHilbertSchmidtSq_le_operator _
          _ = ((k:ℝ)*‖ζ y‖)^2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2
      exact norm_ginibreHermitian_le_sqrt_angularStepEnergy _ (hz y).1 _ (hExp y hy).symm hHS
    · rw [hZero _ (le_of_not_gt hy),norm_zero]
      unfold m
      positivity
  have hf (x : Ω) : ‖f x‖≤(B*K)*Real.sqrt (L/W)*(1+Q x) := by
    by_cases hx : x∈E
    · have hClose : ginibreOrderedFinProduct (γ x)=1 := hx.2
      have hY (i : Fin (l+1)) : Y x (finRotate (l+1) i)=Y x i*γ x i :=
        ginibreClosedHeightReadout_rotate U₀ (γ x) hClose i
      have h := hSource a v ha hv l hl (Y x) (ξ x) (hHerm x)
        (fun i ↦ (hR x i).trans (min_le_right _ _)) hY W hW
      have hSum : (l+1:ℂ)⁻¹=(L⁻¹:ℝ) := by simp [L,Complex.ofReal_inv]
      have h1 : ‖f x‖≤B*((W/Real.sqrt (W*L))*(∑ i, ‖ξ x i‖^2))+
          B*(L⁻¹*(∑ i, ‖ξ x i‖)) := by
        unfold f
        rw [Set.indicator_of_mem hx]
        simpa only [ginibreCenteredMicroscopicTrace,ginibreOrbitalHeightAverage,ginibreOrbitalTrace,
          ginibreMatrixOperatorNorm,div_eq_mul_inv,hSum,L,V] using h
      have h2 := ginibreMicroscopicSourceEnergyEnvelope_le p hb hb₁ hD.le
        (show 0≤m by unfold m; positivity) hA hW hτ hτA
        (fun i ↦ ‖ξ x i‖) (fun i ↦ ‖ζ (x i)‖) (fun i ↦ ginibreAngularStepEnergy (x i))
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ ginibreAngularStepEnergy_nonneg _)
        (hMem x) (fun i ↦ hζNorm (x i))
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h2
      change _≤K*Real.sqrt (L/W)*(1+Q x) at h2
      calc
        _ ≤ _ := h1
        _ = B*((W/Real.sqrt (W*L))*(∑ i, ‖ξ x i‖^2)+L⁻¹*(∑ i, ‖ξ x i‖)) := by ring
        _ ≤ B*(K*Real.sqrt (L/W)*(1+Q x)) := mul_le_mul_of_nonneg_left h2 hB.le
        _ = _ := by ring
    · have h0 : f x=0 := Set.indicator_of_notMem hx _
      rw [h0,norm_zero]
      exact mul_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg _)) (by linarith [hQ x])
  obtain ⟨hfExp,hfMom⟩ := hMom τ W hτ hW l hl' (hSmall.trans (min_le_right _ _)) hWidth f hf
  have hfSq := hfMom 2
  rw [Real.sq_sqrt (by positivity : 0≤L/W)] at hfSq
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] at hfSq
  have hgm : Measurable g :=
    ((measurable_ginibreOrbitalHeightAverage V).comp (measurable_const.prodMk hγ)).sub measurable_const
  have hgSq : (∫⁻ x in S, ENNReal.ofReal (‖g x‖^2) ∂ν)≤ENNReal.ofReal (H^2*C₁*A*(L/W)) := by
    have h := lintegral_sq_ginibreOrbitalHeightAverage_sub_le ν S γ hγ hC₁.le
      (show 0≤L*τ by positivity) hPre' V U₀
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change (ginibreOrbitalDriftBound V)^2*C₁*(L*τ)≤H^2*C₁*A*(L/W)
    have hLA : L*τ≤A*(L/W) := by
      rw [show A*(L/W)=L*(A/W) by ring]
      exact mul_le_mul_of_nonneg_left hτA hL.le
    calc
      _ ≤ H^2*C₁*(L*τ) := by gcongr
      _ ≤ H^2*C₁*(A*(L/W)) := mul_le_mul_of_nonneg_left hLA (by positivity)
      _ = _ := by ring
  have hsum : ∀ᵐ x ∂ν.restrict S, F x=f x+g x := by
    filter_upwards [ae_restrict_mem hS,hClosed] with x hx hc
    have hxe : x∈E := ⟨hx,hc⟩
    change _=E.indicator _ x+_
    rw [Set.indicator_of_mem hxe]
    dsimp only [F,Y,g,V]
    abel
  have hfLe : (∫⁻ x in S, ENNReal.ofReal (‖f x‖^2) ∂ν)≤
      ENNReal.ofReal (2*C₂^2*C₂*(L/W)) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hfSq
  refine ⟨hγ,hClosed,?_,?_⟩
  · let w (x : Ω) := ENNReal.ofReal (‖g x‖^2)
    have hw : Measurable w := ENNReal.measurable_ofReal.comp (hgm.norm.pow_const _)
    calc
      _ ≤ ∫⁻ x in S, 2*(ENNReal.ofReal (‖f x‖^2)+w x) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hsum] with x hx
        rw [hx,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_)
        nlinarith only [sq_nonneg (‖f x‖-‖g x‖)]
      _ ≤ ENNReal.ofReal (2*(2*C₂^2*C₂+H^2*C₁*A)*(L/W)) := by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ hw]
        have he := mul_le_mul' (show (2:ℝ≥0∞)≤2 from le_rfl) (add_le_add hfLe hgSq)
        refine he.trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
  · calc
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp (P*H))*ENNReal.ofReal (Real.exp (P*‖f x‖)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hsum] with x hx
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        rw [hx]
        have hg : ‖g x‖≤H := (norm_ginibreOrbitalHeightAverage_sub_uniform_le V U₀ (γ x)).trans hH
        have h := mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) hP.le
        linarith only [h,mul_le_mul_of_nonneg_left hg hP.le]
      _ ≤ ENNReal.ofReal (Real.exp (P*H)*C₂) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact mul_le_mul' le_rfl ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hfExp)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))


set_option maxHeartbeats 9000000 in
theorem exists_ginibreMicroscopicSource_heat_comparison (k : ℕ) (hk : 0<k)
    {qMax A P : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hA : 0<A) (hP : 0<P)
    (a : ℂ) (v : Fin k → ℂ) :
    ∃ R s : ℝ, 0<R ∧ 0<s ∧ ∀ b D : ℝ, 0≤b → b<1 → 0<D →
      ∃ T η C : ℝ, 0<T ∧ 0<η ∧ 0<C ∧ ∀ τ W : ℝ, 0<τ → 0<W → τ≤A/W →
      ∀ l : ℕ, 3≤l+1 → (l+1:ℝ)*τ≤T → (l+1:ℝ)/W≤η →
      ∀ q ∈ Icc (0:ℝ) qMax, ∀ ε : ℝ, ∀ ζ : G[k] → M[k], Measurable ζ →
      (∀ y, (ζ y).IsHermitian ∧ ‖ζ y‖≤s) →
      (∀ y, ginibreAngularStepEnergy y<ε → ginibreMatrixExponential (Complex.I • ζ y)=y.val) →
      (∀ y, ε≤ginibreAngularStepEnergy y → ζ y=0) →
      let Ω := Fin (l+1) → G[k]
      let S : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
      let ν := ginibreSpectralHeatBridge k τ l
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      ∀ ξ : Ω → Fin (l+1) → M[k], Measurable ξ →
      ∀ hHerm : ∀ x i, (ξ x i).IsHermitian,
      (∀ x i, ‖ξ x i‖≤R) →
      (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) →
      (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) →
      ∀ U₀ : G[k],
      let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
      let F (x : Ω) := ginibreCenteredMicroscopicTrace a v W (ginibreClosedHeightReadout U₀ (γ x)) -
        ginibreOrbitalTrace (Matrix.diagonal v) U₀
      Measurable γ ∧ (∀ᵐ x ∂ν.restrict S, ginibreOrderedFinProduct (γ x)=1) ∧
      (∫⁻ x in S, ENNReal.ofReal (‖F x‖^2) ∂ν)≤ENNReal.ofReal (C*((l+1:ℝ)/W)) ∧
      (∫⁻ x in S, ENNReal.ofReal (Real.exp (P*‖F x‖)) ∂ν)≤ENNReal.ofReal C := by
  obtain ⟨R,s,hR,hs,h⟩ := exists_ginibreMicroscopicSource_heat_comparison_uniform k hk hq₀ hq₁ hA hP
    (norm_nonneg a) (norm_nonneg v)
  refine ⟨R,s,hR,hs,fun b D hb hb₁ hD ↦ ?_⟩
  obtain ⟨T,η,C,hT,hη,hC,h'⟩ := h b D hb hb₁ hD
  exact ⟨T,η,C,hT,hη,hC,h' a v le_rfl le_rfl⟩

end NHBandPoisson
