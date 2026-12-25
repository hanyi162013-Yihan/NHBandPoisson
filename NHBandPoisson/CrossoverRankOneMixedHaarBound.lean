module

public import NHBandPoisson.CrossoverRankOneMixedHaarIntegral
public import NHBandPoisson.CrossoverRankOneMixedWindingBound
public import NHBandPoisson.CrossoverRankOneMixedPhysicalNormalization
public import NHBandPoisson.CrossoverPinnedRankOneMixedDefectLimit

/-! The full Schur intensity has the two-energy bound after the
regular and exceptional winding sectors are combined. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 4700000 in
theorem exists_eventually_crossoverRankOnePinTestIntensity_normalized_le
    {δ T : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T) :
    ∃ A C : ℝ, 0<A ∧ 0<C ∧
      ∀ (l k : ℕ→ℕ) (a z : ℕ→ℂ), Tendsto k atTop atTop →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ δ≤1-‖a n‖^2 ∧ δ≤1-‖z n‖^2) →
      Tendsto (fun n ↦ |‖z n‖^2-‖a n‖^2|) atTop (𝓝 0) →
      ∀ {G S : ℝ}, 0≤G → 0≤S →
      (∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ) ∧
        ((l n+1:ℕ):ℝ)*|‖z n‖^2-‖a n‖^2|≤G ∧
        ((l n+1:ℕ):ℝ)*‖z n-a n‖≤S) →
      ∀ᶠ n in atTop,
        let d := crossoverRankOneRingLayout (l n) (k n)
        let q := schurFlagRingPivots d (by omega : 1≤1+k n)
        let N := (k n+1)*(l n+1)
        let I := crossoverRankOnePinTestIntensity d q (a n) (z n)
        I≠⊤ ∧ I.toReal/((N:ℝ)/Real.pi)≤
          Real.exp ((N:ℝ)*(‖z n‖^2-‖a n‖^2))*(A*Real.exp (C*(G+S))) := by
  obtain ⟨ρ₀,d₀,r,A₀,B₀,C₀,hρ₀,hd₀,hr,hr',hA₀,hB₀,hC₀,N₀,H₀⟩ :=
    exists_sum_norm_integral_crossoverRankOnePhysicalMixedRegular_le hδ hδ₁ hT
  obtain ⟨η,s,D,hη,_,_,_,N₁,H₁⟩ :=
    exists_crossoverRankOneRadialMoments_regular (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  obtain ⟨ε₀,d₁,r₁,A₁,B₁,C₁,C₂,K,c,α,C₃,hε₀,hd₁,_,_,_,_,_,hC₂,_,hc,_,hα,_,N₂,H₂⟩ :=
    exists_crossoverPinnedRankOneMixedDefect_bounded hδ hδ₁
  obtain ⟨ε₁,d₂,hε₁,hd₂,H₃⟩ := exists_tendsto_crossoverPinnedRankOneMixedDefectSum hδ hδ₁
  let ρ := min ρ₀ (min (η/2) Real.pi)
  let ε := min (ρ/2) (min ε₀ ε₁)
  let d := min d₀ (min d₁ d₂)
  let c₀ := (min (2/3) (2*δ))⁻¹
  let A := A₀*Real.exp C₀+1
  let C := C₀+B₀+c₀
  have hρ : 0<ρ := lt_min hρ₀ (lt_min (half_pos hη) Real.pi_pos)
  have hε : 0<ε := lt_min (half_pos hρ) (lt_min hε₀ hε₁)
  have hd : 0<d := lt_min hd₀ (lt_min hd₁ hd₂)
  have hCut : 2*ε≤ρ := by linarith only [min_le_left (ρ/2) (min ε₀ ε₁)]
  have hπ : ρ≤Real.pi := (min_le_right _ _).trans (min_le_right _ _)
  have hηρ : 2*ρ≤η := by
    have h := (min_le_right ρ₀ _).trans (min_le_left (η/2) Real.pi)
    linarith only [h]
  have hc₀ : 0<c₀ := inv_pos.mpr (lt_min (by norm_num) (by positivity))
  refine ⟨A,C,by unfold A; positivity,by unfold C; positivity,?_⟩
  intro l k a z hk hBulk hGap G S hG hS hCtrl
  have hGap₀ := hGap.eventually_le_const hd
  let L (n : ℕ) := ((l n+1:ℕ):ℝ)
  let W (n : ℕ) := (k n+1:ℝ)
  let Q (n : ℕ) (j : ℤ) (v : Fin (l n)→ℝ×ℝ) :=
    (crossoverPinnedPhysicalRadialChart j v).siteComplement
  have hGeo : ∀ᶠ n in atTop, 3≤l n+1 ∧ δ≤1-‖a n‖^2 ∧ δ≤1-‖z n‖^2 ∧
      |‖z n‖^2-‖a n‖^2|≤d₂ := by
    filter_upwards [hBulk,hGap₀] with n hn hg
    exact ⟨hn.1,hn.2.1,hn.2.2,hg.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hErrors := H₃ ε ⟨hε,(min_le_right _ _).trans (min_le_right _ _)⟩
    l k a z hk hGeo hT hG hS hCtrl Q
    (Eventually.of_forall fun n m v ↦ (crossoverPinnedPhysicalRadialChart m v).siteCompletion)
  have hDef := hErrors.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hW : Tendsto W atTop atTop := by
    have ht : Tendsto (fun j : ℕ ↦ (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := ht.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
    exact h.congr (fun n ↦ by simp only [Function.comp_apply,Nat.cast_succ,W])
  have hExpWidth : ∀ᶠ n in atTop, T*(W n*r^(k n+1))≤1 := by
    have h := (tendsto_crossoverRadialGeometricWidth k hk hr hr').const_mul T
    rw [mul_zero] at h
    simpa only [W,Nat.cast_succ] using h.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hcmin : 0<min (δ/9) c := lt_min (by positivity) hc
  have hSqrt := (Real.tendsto_sqrt_atTop.comp hW).eventually_ge_atTop
    (max (4*C₂) (2/min (δ/9) c))
  filter_upwards [hBulk,hGap₀,hCtrl,hDef,hExpWidth,hW.eventually_ge_atTop (C₂/α),hSqrt,
    (tendsto_atTop.1 hk) (max N₀ (max N₁ N₂))] with n hn hg hcN hDefN hExpN hWide hSq hN
  obtain ⟨hLen,ha,hz⟩ := hn
  obtain ⟨hTime,hGₙ,hSₙ⟩ := hcN
  have hWn : 0<W n := by unfold W; positivity
  have hTime' : L n/((k n+1:ℕ):ℝ)≤T := by
    rw [Nat.cast_succ]
    exact (div_le_iff₀ hWn).mpr hTime
  have hWide₁ : C₂≤α*W n := ((div_le_iff₀ hα).mp hWide).trans_eq (mul_comm _ _)
  have hWide₂ : 4*C₂≤Real.sqrt (W n) := (le_max_left _ _).trans hSq
  have hWide₃ : 2≤min (δ/9) c*Real.sqrt (W n) :=
    ((div_le_iff₀ hcmin).mp ((le_max_right _ _).trans hSq)).trans_eq (mul_comm _ _)
  have hRad (p x : ℝ) (h : |p|+|x|≤η) :
      crossoverRankOneRadialMoment (k n) 0 (W n) ((‖z n‖^2:ℝ):ℂ)
        (crossoverRankOneAngularFactor p x)≠0 :=
    (H₁ (k n) ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      (sq_nonneg ‖z n‖) (show ‖z n‖^2≤1-δ by linarith only [hz]) h).2.1
  let J₀ := crossoverRankOneAdmissibleWindings (l n+1)
  let μ := (volume : Measure (Fin (l n)→ℝ)).prod (volume : Measure (Fin (l n)→ℝ))
  let X := Fin (l n)→ℝ×ℝ
  let R (m : ℤ) := crossoverRankOnePinnedCoordinates (l:=l n) m
  let Y (m : ℤ) (D : Finset (Fin (l n+1))) :=
    ∫⁻ v : X,crossoverPinnedRankOneMixedDefectDensity ε D (k n) (a n) (z n) m (Q n m) v
  have hTop (m : ℤ) (D : Finset (Fin (l n+1))) : Y m D≠⊤ :=
    (H₂ (k n) ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) (l n) hLen (a n) (z n) ha hz
      (hg.trans ((min_le_right _ _).trans (min_le_left _ _))) ε ⟨hε,(min_le_right _ _).trans (min_le_left _ _)⟩
      D m (Q n m) (fun v ↦ (crossoverPinnedPhysicalRadialChart m v).siteCompletion)
      hWide₁ hWide₂ hWide₃).1
  let F (m : ℤ) := crossoverPinnedRankOneMixedSignedTest (l:=l n) m (k n) (a n) (z n)
  let P (m : ℤ) := ∫ v : X,(crossoverPinnedRankOnePrincipalChart m).indicator (F m) v
  let U (m : ℤ) := ∫ v : X,(crossoverPinnedRankOneRegularChart m ρ).indicator (F m) v
  have hPart (m : ℤ) : Integrable ((crossoverPinnedRankOnePrincipalChart m).indicator (F m)) volume ∧
      ‖P m-U m‖≤∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,(Y m D).toReal :=
    integrable_and_norm_integral_crossoverPinnedRankOneMixedPrincipal_sub_regular_le hLen m (k n) (a n) (z n)
      hCut hπ (fun p x h ↦ hRad p x (h.trans (hCut.trans (le_trans (by linarith only [hρ]) hηρ)))) (hTop m)
  have hComp (m : ℤ) (v : (Fin (l n)→ℝ)×(Fin (l n)→ℝ)) :
      Matrix.fromCols (Q n m (R m v)) (ginibreCycleFrameAdjoint (l n)
        (crossoverRankOnePhysicalFrame (crossoverRankOneFreeArray v.1))*ginibreCycleNormalColumns (l n))
      ∈ Matrix.unitaryGroup _ ℂ := by
    have h := (crossoverPinnedPhysicalRadialChart m (R m v)).siteCompletion
    change Matrix.fromCols (Q n m (R m v)) (ginibreCycleFrameAdjoint (l n)
      (crossoverRankOnePhysicalFrame (crossoverPinnedRankOnePositive m (R m v)))*
        ginibreCycleNormalColumns (l n))∈Matrix.unitaryGroup _ ℂ at h
    rw [crossoverRankOnePinnedCoordinates_positive] at h
    exact h
  have hFree (m : ℤ) : U m=∫ v,crossoverRankOnePhysicalMixedFreeDeterminant ρ (k n) (a n) (z n) m
      (Q n m (R m v)) v ∂μ := by
    unfold U
    rw [← (volume_preserving_crossoverRankOnePinnedCoordinates (l:=l n) m).integral_comp']
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ crossoverPinnedRankOneMixedRegular_eq_free m (k n) (a n) (z n) ρ v
      (fun p y h ↦ hRad p y (h.trans hηρ))
  let scale := crossoverRankOneMixedPhysicalScale (l n) (k n) (a n) (z n)
  have hScale : 0<scale := crossoverRankOneMixedPhysicalScale_pos hδ hδ₁ (l n) (k n) (a n) (z n) ha hz
  have hNorm : 0<crossoverRankOnePhysicalNormalization (l n) (k n) (a n) :=
    crossoverRankOnePhysicalNormalization_pos hδ hδ₁ (l n) (k n) (a n) ha
  have hReg : ∑ m ∈ J₀,‖U m‖≤scale*
      (A₀*Real.exp (C₀*L n*(|‖z n‖^2-‖a n‖^2|+r^(k n+1))+B₀*L n*‖z n-a n‖)) := by
    simp only [hFree]
    exact H₀ (k n) ((le_max_left _ _).trans hN) (l n) hLen hTime' (a n) (z n) ha hz
      (hg.trans (min_le_left _ _)) ρ hρ (min_le_left _ _) (fun m v ↦ Q n m (R m v)) hComp
  have hErr : ∑ m ∈ J₀,∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,(Y m D).toReal≤scale := by
    change (∑ m ∈ J₀,∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,
      (Y m D).toReal/scale)≤1 at hDefN
    simp_rw [← Finset.sum_div] at hDefN
    exact ((div_le_iff₀ hScale).mp hDefN).trans_eq (one_mul _)
  let V := ∑ m ∈ J₀,P m
  have hSum : ‖V‖≤scale*(A*Real.exp (C₀*G+B₀*S)) := by
    have hTri (m : ℤ) : ‖P m‖≤‖U m‖+‖P m-U m‖ := by
      calc
        ‖P m‖ = ‖(P m-U m)+U m‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans_eq (add_comm _ _)
    have hR : L n*r^(k n+1)≤1 :=
      ((mul_le_mul_of_nonneg_right hTime (by positivity)).trans_eq (mul_assoc _ _ _)).trans hExpN
    have hD : C₀*L n*(|‖z n‖^2-‖a n‖^2|+r^(k n+1))+B₀*L n*‖z n-a n‖≤
        C₀+(C₀*G+B₀*S) := by
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hGₙ hR) hC₀.le,
        mul_le_mul_of_nonneg_left hSₙ hB₀.le]
    calc
      ‖V‖ ≤ ∑ m ∈ J₀,‖P m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ J₀,(‖U m‖+∑ D ∈ (Finset.univ : Finset (Fin (l n+1))).powerset.erase ∅,(Y m D).toReal) :=
        Finset.sum_le_sum fun m _ ↦ (hTri m).trans (add_le_add le_rfl (hPart m).2)
      _ ≤ scale*(A₀*Real.exp (C₀+(C₀*G+B₀*S)))+scale := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hReg.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) hA₀.le) hScale.le)) hErr
      _ ≤ _ := by
        rw [Real.exp_add]
        have hOne : 1≤Real.exp (C₀*G+B₀*S) := Real.one_le_exp (by positivity)
        unfold A
        nlinarith only [mul_le_mul_of_nonneg_left hOne hScale.le]
  intro d₀' q N I
  obtain ⟨hI,hEq⟩ := crossoverRankOnePinTestIntensity_eq_pinned_mixed hδ hδ₁ hLen d₀' q (a n) (z n) ha
    (fun m _ ↦ (hPart m).1)
  refine ⟨hI,?_⟩
  have hNπ : 0<(N:ℝ)/Real.pi := by unfold N; positivity
  have hEq' : (I.toReal:ℂ)=(((N:ℝ)/Real.pi:ℝ):ℂ)*(V/(crossoverRankOnePhysicalNormalization (l n) (k n) (a n):ℂ)) := hEq
  have hReal := congrArg (fun c : ℂ ↦ ‖c‖) hEq'
  simp only [Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,norm_mul,norm_div,
    Real.norm_of_nonneg hNπ.le,Real.norm_of_nonneg hNorm.le] at hReal
  rw [hReal,mul_div_cancel_left₀ _ hNπ.ne']
  have hCompare := crossoverRankOneMixedPhysicalScale_le_normalization hδ hδ₁ (l n) (k n) (a n) (z n) ha hz
  let dE := ‖z n‖^2-‖a n‖^2
  let H := crossoverRankOnePhysicalNormalization (l n) (k n) (a n)
  have hN₀ : (N:ℝ)=L n*W n := by unfold N L W; push_cast; ring
  have hP₀ : (l n:ℝ)*|dE|/min (2/3) (2*δ)≤c₀*G := by
    have hJ : (l n:ℝ)≤L n := Nat.cast_le.mpr (Nat.le_succ _)
    have h := (mul_le_mul_of_nonneg_right hJ (abs_nonneg dE)).trans hGₙ
    unfold c₀
    rw [div_eq_mul_inv,mul_comm ((min (2/3) (2*δ))⁻¹) G]
    exact mul_le_mul_of_nonneg_right h hc₀.le
  apply (div_le_iff₀ hNorm).mpr
  refine hSum.trans ?_
  calc
    _ ≤ H*Real.exp ((N:ℝ)*dE)*Real.exp (c₀*G)*(A*Real.exp (C₀*G+B₀*S)) := by
      have hS' : scale≤H*Real.exp ((N:ℝ)*dE)*Real.exp (c₀*G) := by
        rw [hN₀]
        exact hCompare.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hP₀) (by positivity))
      exact mul_le_mul_of_nonneg_right hS' (by positivity)
    _ ≤ _ := by
      have hX : Real.exp (c₀*G)*Real.exp (C₀*G+B₀*S)≤Real.exp (C*(G+S)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        unfold C
        nlinarith only [mul_nonneg hc₀.le hS,mul_nonneg hC₀.le hS,mul_nonneg hB₀.le hG]
      calc
        _ = (H*Real.exp ((N:ℝ)*dE)*A)*(Real.exp (c₀*G)*Real.exp (C₀*G+B₀*S)) := by ring
        _ ≤ (H*Real.exp ((N:ℝ)*dE)*A)*Real.exp (C*(G+S)) :=
          mul_le_mul_of_nonneg_left hX (by unfold H A; positivity)
        _ = _ := by unfold H dE; ring

end NHBandPoisson
