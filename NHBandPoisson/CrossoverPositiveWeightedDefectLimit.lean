module

public import NHBandPoisson.CrossoverPositiveWeightedDefectSector
public import NHBandPoisson.CrossoverPositiveDefectUnion
public import NHBandPoisson.CrossoverPositiveDefectHaarReadout

/-! Positive-frame defects still vanish in tangent units after paying
a fixed power of the width and exponential site costs per failure. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "X[" k "," l "]" => Fin l → HermitianMatrixCoordinates (k+1)
local notation "J[" l "]" => Fin (l+1)

def crossoverPositiveDefectMarkedHaar {k l : ℕ}
    (r C K W q : ℝ) (t p : ℕ) (y : X[k,l]) : ℝ≥0∞ :=
  let D := crossoverPositiveDefectSet r y
  ENNReal.ofReal ((K*W^t)^D.card) *
    (ENNReal.ofReal (Real.exp (C*∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i))) *
      crossoverPositiveClosedHaarWeight (W+p) q y)

theorem measurable_crossoverPositiveDefectMarkedHaar {k l : ℕ}
    (r C K q : ℝ) (W t p : ℕ) : Measurable (crossoverPositiveDefectMarkedHaar (k:=k) (l:=l) r C K W q t p) := by
  let S (D : Finset J[l]) := {y : X[k,l] | crossoverPositiveDefectSet r y = D}
  let F (D : Finset J[l]) (y : X[k,l]) := ENNReal.ofReal ((K*(W:ℝ)^t)^D.card) *
    (ENNReal.ofReal (Real.exp (C*∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i))) *
      crossoverPositiveClosedHaarWeight ((W+p:ℕ):ℝ) q y)
  have hF (D : Finset J[l]) : Measurable (F D) := by
    have hsum : Measurable (fun y : X[k,l] =>
        ∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i)) :=
      Finset.measurable_sum _ (fun i _ => (measurable_crossoverPositiveDefectSiteCost k).comp
        ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates))
    exact measurable_const.mul ((hsum.const_mul C).exp.ennreal_ofReal.mul
      (measurable_crossoverPositiveClosedHaarWeight (W+p) q))
  have he (y : X[k,l]) : crossoverPositiveDefectMarkedHaar r C K W q t p y =
      ∑ D : Finset J[l], (S D).indicator (F D) y := by
    rw [Finset.sum_eq_single (crossoverPositiveDefectSet r y)]
    · rw [indicator_of_mem (show y ∈ S (crossoverPositiveDefectSet r y) from rfl)]
      simp only [crossoverPositiveDefectMarkedHaar,F,Nat.cast_add]
    · intro D _ hD
      exact indicator_of_notMem (show y ∉ S D from fun hy => hD hy.symm) _
    · simp
  rw [show crossoverPositiveDefectMarkedHaar r C K W q t p = _ from funext he]
  exact Finset.measurable_sum _ (fun D _ => (hF D).indicator (measurableSet_crossoverPositiveDefectSector r D))

set_option maxHeartbeats 6400000 in
theorem exists_tendsto_crossoverPositiveDefectMarkedHaar_div
    (k t : ℕ) {δ H ε C K : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : 0 < H)
    (hε : 0 < ε) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ p : ℕ, ∃ r > 0,
      (∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
        ∀ j, |ginibreHermitianTangentComponent x j| ≤ ε) ∧
      ∀ (q : ℕ → ℝ), (∀ m, 0 ≤ q m) → (∀ m, q m ≤ 1-δ) →
      ∀ (l W : ℕ → ℕ), Tendsto l atTop atTop → Tendsto W atTop atTop →
      (∀ᶠ m in atTop, ((l m+1:ℕ):ℝ)/(W m:ℝ) ≤ H) →
      Tendsto (fun m =>
        (∫⁻ y : X[k,l m] in {y | crossoverPositiveDefectSet r y ≠ ∅},
          crossoverPositiveDefectMarkedHaar r C K (W m:ℝ) (q m) t p y) /
            ginibreFrameTangentFreePartition (k+1) (l m) (q m) ((W m+p:ℕ):ℝ)) atTop (𝓝 0) := by
  obtain ⟨p,r,A,B,P,b,hr,hA,hB,hP,hb,hChart,hSector⟩ :=
    exists_crossoverPositiveDefectSector_relative_bounds_with_siteCost k hδ hδ₁ hH hε hC
  refine ⟨p,r,hr,hChart,?_⟩
  intro q hq hBulk l W hL hW hRatio
  let w (m : ℕ) := (W m:ℝ)
  let d := Fintype.card (GinibreHermitianComponent (k+1))
  let T := max 1 (P*K)
  let s m := (P*K)*(w m)^t*Real.exp (-b*w m)
  let s₀ m := (T*w m)^(t+1)*Real.exp (-b*w m)
  let a m := A*(w m)^d*Real.exp (B*Real.sqrt (w m))
  let G m := a m*crossoverDefectSetSum (l m+1) (s₀ m)
  have hWide : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hLW : ∀ᶠ m in atTop, (((l m+1:ℕ):ℝ)) ≤ H*w m := by
    filter_upwards [hRatio,hWide.eventually_ge_atTop 1] with m hm hw
    exact (div_le_iff₀ (zero_lt_one.trans_le hw)).mp hm
  have hT : 1 ≤ T := le_max_left _ _
  have hG : Tendsto (fun m => ENNReal.ofReal (G m)) atTop (𝓝 0) := by
    have h := (tendsto_crossoverDefectSetSum_weighted w (fun m => l m+1) hWide hH.le hB.le
      (zero_le_one.trans hT) hb hLW d (t+1)).const_mul A
    have h' : Tendsto G atTop (𝓝 0) := by simpa only [G,a,s₀,mul_zero,mul_assoc] using h
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hW.eventually hSector,hL.eventually_ge_atTop 2,hRatio,hWide.eventually_ge_atTop 1]
    with m hm hl hR hw
  let n := l m
  let Z := ginibreFrameTangentFreePartition (k+1) n (q m) ((W m+p:ℕ):ℝ)
  let F := crossoverPositiveDefectMarkedHaar (k:=k) (l:=n) r C K (w m) (q m) t p
  have hss : s m ≤ s₀ m := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hP₀ : P*K ≤ T^(t+1) := (le_max_right _ _).trans (le_self_pow₀ hT (by omega))
    rw [mul_pow]
    exact mul_le_mul hP₀ (pow_le_pow_right₀ hw (by omega)) (by unfold w; positivity)
      (pow_nonneg (zero_le_one.trans hT) _)
  have hSect (D : Finset J[n]) :
      (∫⁻ y, ({y : X[k,n] | crossoverPositiveDefectSet r y = D}).indicator F y) ≤
        ENNReal.ofReal (a m*(s₀ m)^D.card)*Z := by
    let S : Set X[k,n] := {y | crossoverPositiveDefectSet r y = D}
    let c := ENNReal.ofReal ((K*(w m)^t)^D.card)
    let f (y : X[k,n]) := ENNReal.ofReal (Real.exp
      (C*∑ i ∈ D, crossoverPositiveDefectSiteCost (ginibreFrameCloseCoordinates y i))) *
        crossoverPositiveClosedHaarWeight ((W m+p:ℕ):ℝ) (q m) y
    have he (y : X[k,n]) : S.indicator F y = c*S.indicator f y := by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy,indicator_of_mem hy]
        change crossoverPositiveDefectSet r y = D at hy
        simp only [F,c,f,crossoverPositiveDefectMarkedHaar,hy,w,Nat.cast_add]
      · rw [indicator_of_notMem hy,indicator_of_notMem hy,mul_zero]
    change (∫⁻ y, S.indicator F y) ≤ _
    rw [show S.indicator F = _ from funext he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hm n (by unfold n; omega) hR (hq m) (hBulk m) D)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by unfold w; positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    change (K*(w m)^t)^D.card * (a m*(P*Real.exp (-b*w m))^D.card) ≤ a m*(s₀ m)^D.card
    rw [mul_left_comm,← mul_pow]
    have heq : K*(w m)^t*(P*Real.exp (-b*w m)) = s m := by unfold s; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold s w; positivity) hss _) (by unfold a w; positivity)
  have hTail := lintegral_crossoverPositiveDefectUnion_le r F
    (measurable_crossoverPositiveDefectMarkedHaar r C K (q m) (W m) t p)
    (by unfold s₀ w; positivity) (by unfold a w; positivity) Z hSect
  have hWpos : 0 < (W m+p:ℕ) := by
    have h' : 0 < W m := by exact_mod_cast (show 0 < (W m:ℝ) from zero_lt_one.trans_le hw)
    omega
  obtain ⟨hZ₀,hZ₁,_⟩ := ginibreFrameTangentFreeDensity (k := k+1) (n := n)
    (W := ((W m+p:ℕ):ℝ)) (hq m) hδ hδ₁ (hBulk m) (by exact_mod_cast hWpos)
  change (∫⁻ y in {y : X[k,n] | crossoverPositiveDefectSet r y ≠ ∅}, F y) * Z⁻¹ ≤ _
  refine (mul_le_mul' hTail le_rfl).trans_eq ?_
  rw [mul_assoc,ENNReal.mul_inv_cancel hZ₀ hZ₁,mul_one]

end NHBandPoisson
