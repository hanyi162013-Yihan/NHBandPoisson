module

public import NHBandPoisson.CrossoverArcCompanionNormalizedDefect
public import NHBandPoisson.CrossoverArcCompanionSourceBudget
public import NHBandPoisson.CrossoverPinnedRankOneMixedDefectLimit
public import NHBandPoisson.CrossoverRankOneRegularDeterminantLimit
public import NHBandPoisson.CrossoverRankOnePhysicalRegularWinding

/-! The normalized sum of all damaged sectors vanishes, including
the number of admissible windings and the dropped site. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

def crossoverArcCompanionDefectSum (l k : ℕ) (a g : Fin (l+1) → ℂ) (w gauge : ℂ) (ε : ℝ) : ℝ :=
  ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
    ∑ D ∈ (Finset.univ : Finset (Fin (l+1))).powerset.erase ∅,
      (∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v).toReal /
        crossoverRankOneMixedPhysicalScale l k 0 0

theorem exists_tendsto_crossoverArcCompanionDefectSum :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ (l k : ℕ → ℕ)
      (a g : (n : ℕ) → Fin (l n+1) → ℂ) (w gauge : ℕ → ℂ) (B : ℕ → ℝ),
      Tendsto k atTop atTop → ∀ {T G J : ℝ}, 0<T → 0≤G → 0≤J →
      (∀ᶠ n in atTop,
        let L := ((l n+1:ℕ):ℝ)
        let W := (k n+1:ℝ)
        3≤l n+1 ∧ L≤T*W ∧ W*L*(B n+‖w n‖)^2≤G ∧ ‖Complex.exp (gauge n)‖^2≤J ∧
          (∀ i, ‖a n i‖≤B n) ∧ (∀ i, ‖g n i‖≤1)) →
      (∀ᶠ n in atTop, ∀ (D : Finset (Fin (l n+1))) (m : ℤ),
        (∫⁻ v,crossoverArcCompanionDefectSector ε D (k n) (a n) (g n) (w n) (gauge n) m v) ≠ ⊤) ∧
      Tendsto (fun n ↦ crossoverArcCompanionDefectSum (l n) (k n) (a n) (g n) (w n) (gauge n) ε)
        atTop (𝓝 0) := by
  obtain ⟨ε₀,δ,r,A,C₀,K,C,H,c,α,C₁,hε₀,hδ,hr,hr',hA,hC₀,hK,hC,hH,hc,hc₁,hα,hC₁,N,hSector⟩ :=
    exists_crossoverArcCompanionDefectSector_bounded
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε l k a g w gauge B hk T G J hT hG hJ hCtrl
  let L (n : ℕ) := l n+1
  let W (n : ℕ) := (k n+1:ℝ)
  let U (_ : ℕ) := (0:ℝ)
  let K' := max 1 (H*T)
  let M := A*J*Real.exp (C₀*(G+1)+4*K*Real.sqrt (T*G)+2*G)
  let D₀ n := (Finset.univ : Finset (Fin (L n))).powerset.erase ∅
  let F (n j : ℕ) := crossoverScalarDefectMajorant (L n) (U n) (W n) ε 1 c α C C₁ j
  have hW : Tendsto W atTop atTop := by
    have ht : Tendsto (fun j : ℕ ↦ (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := ht.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
    exact h.congr (fun n ↦ by simp only [Function.comp_apply,Nat.cast_succ,W])
  have hW₁ (n : ℕ) : 1≤W n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hBulk : ∀ᶠ n in atTop, U n≤1-1 := Filter.Eventually.of_forall fun _ ↦ by norm_num [U]
  have hAspect : ∀ᶠ n in atTop, (L n:ℝ)≤T*W n := hCtrl.mono fun _ h ↦ h.2.1
  have hTend := (tendsto_crossoverScalarDefectMajorant_width_weighted_sum W U L hW (B := C) (K := K') hT.le zero_lt_one hc hα
    hε.1 hC₁.le (show (0:ℝ)≤0 by norm_num) (le_max_left 1 (H*T)) hAspect hBulk 1 6).const_mul ((2*T+1)*M)
  simp only [pow_one,zero_mul,Real.exp_zero,mul_one,mul_zero] at hTend
  have hRad : ∀ᶠ n in atTop, T*(W n*r^(k n+1))≤1 := by
    have h := (tendsto_crossoverRadialGeometricWidth k hk hr hr').const_mul T
    rw [mul_zero] at h
    simpa only [W,Nat.cast_succ] using h.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hWide := (Real.tendsto_sqrt_atTop.comp hW).eventually_ge_atTop
    (max (4*C) (2/min (1/9) c))
  have hMin : 0<min (1/9) c := lt_min (by positivity) hc
  have hBounds : ∀ᶠ n in atTop,
      (∀ (D : Finset (Fin (l n+1))) (m : ℤ),
        (∫⁻ v,crossoverArcCompanionDefectSector ε D (k n) (a n) (g n) (w n) (gauge n) m v) ≠ ⊤) ∧
      crossoverArcCompanionDefectSum (l n) (k n) (a n) (g n) (w n) (gauge n) ε ≤
        ((2*T+1)*M)*(W n * ∑ D ∈ D₀ n,((K'*W n)^6)^(D.card+1)*F n D.card) := by
    filter_upwards [hCtrl,hRad,hWide,hW.eventually_ge_atTop (C/α),hW.eventually_ge_atTop (G/δ),
      (tendsto_atTop.1 hk) N] with n hn hRn hSn hAn hDn hN
    obtain ⟨hLen,hLT,hEnergy,hGauge,ha,hg⟩ := hn
    have hScale := crossoverRankOneMixedPhysicalScale_pos (δ:=1) zero_lt_one le_rfl (l n) (k n)
      0 0 (by norm_num) (by norm_num)
    have hWidth : C≤α*W n := ((div_le_iff₀ hα).mp hAn).trans_eq (mul_comm _ _)
    have hWidth' : 2≤min (1/9) c*Real.sqrt (W n) :=
      ((div_le_iff₀ hMin).mp ((le_max_right _ _).trans hSn)).trans_eq (mul_comm _ _)
    have hR' : (L n:ℝ)*r^(k n+1)≤1 :=
      ((mul_le_mul_of_nonneg_right hLT (by positivity)).trans_eq (mul_assoc _ _ _)).trans hRn
    let t := B n+‖w n‖
    obtain ⟨hq,hQw,hCost⟩ := crossoverArcDefectSourceCost_le_of_budget (a n) (g n) (w n)
      hT.le hC₀.le hK.le ha hg hLT hEnergy hR'
    have hQ' : t^2≤δ := by
      have ht : G≤W n*δ := (div_le_iff₀ hδ).mp hDn
      exact le_of_mul_le_mul_left (hQw.trans ht) (zero_lt_one.trans_le (hW₁ n))
    have hSectors (D : Finset (Fin (L n))) (m : ℤ) := hSector (k n) hN (l n) hLen ε hε D m
      (a n) (g n) (w n) (gauge n) (B n) (t^2) hWidth ((le_max_left _ _).trans hSn) hWidth' hg ha hq hQ'
    refine ⟨fun D m ↦ (hSectors D m).1,?_⟩
    let M' := A*‖Complex.exp (gauge n)‖^2*Real.exp
      (crossoverArcDefectSourceCost (k n) (a n) (g n) (w n) (B n) (t^2) C₀ K r)
    have hExp : M'≤M := by
      unfold M' M
      exact mul_le_mul (mul_le_mul_of_nonneg_left hGauge hA.le) (Real.exp_le_exp.mpr hCost)
        (Real.exp_nonneg _) (mul_nonneg hA.le hJ)
    have hBase : H*(L n:ℝ)≤K'*W n := calc
      _ ≤ H*(T*W n) := mul_le_mul_of_nonneg_left hLT (zero_le_one.trans hH)
      _ = (H*T)*W n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (hW₁ n))
    have hCount : ((crossoverRankOneAdmissibleWindings (L n)).card:ℝ)≤(2*T+1)*W n := by
      rw [card_crossoverRankOneAdmissibleWindings,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      nlinarith only [hLT,hW₁ n]
    have hF (j : ℕ) : 0≤F n j := by
      unfold F crossoverScalarDefectMajorant U
      positivity
    have hLocal (m : ℤ) (D : Finset (Fin (L n))) :
        (∫⁻ v,crossoverArcCompanionDefectSector ε D (k n) (a n) (g n) (w n) (gauge n) m v).toReal /
          crossoverRankOneMixedPhysicalScale (l n) (k n) 0 0≤
          M*(((K'*W n)^6)^(D.card+1)*F n D.card) := by
      have h := (hSectors D m).2
      apply (div_le_iff₀ hScale).mpr
      refine h.trans ?_
      have hf := hF D.card
      have hKL : 0≤H*(L n:ℝ) := by positivity
      have hM' : 0≤M' := by unfold M'; positivity
      let U₀ := ((H*(L n:ℝ))^6)^(D.card+1)
      let U₁ := ((K'*W n)^6)^(D.card+1)
      have hProd : M'*U₀*F n D.card ≤ M*U₁*F n D.card := by
        unfold U₀ U₁
        gcongr
      let scale := crossoverRankOneMixedPhysicalScale (l n) (k n) 0 0
      calc
        _ = scale*(M'*U₀*F n D.card) := by change scale*M'*U₀*F n D.card=_; ring
        _ ≤ scale*(M*U₁*F n D.card) := mul_le_mul_of_nonneg_left hProd hScale.le
        _ = _ := by unfold U₁ scale; ring
    let V := ∑ D ∈ D₀ n, ((K'*W n)^6)^(D.card+1)*F n D.card
    have hV : 0≤V := Finset.sum_nonneg fun D _ ↦ mul_nonneg (by positivity) (hF D.card)
    calc
      _ ≤ ∑ _m ∈ crossoverRankOneAdmissibleWindings (L n), M*V := by
        apply Finset.sum_le_sum
        intro m _
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun D _ ↦ hLocal m D
      _ = ((crossoverRankOneAdmissibleWindings (L n)).card:ℝ)*(M*V) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((2*T+1)*W n)*(M*V) := mul_le_mul_of_nonneg_right hCount (mul_nonneg (by positivity) hV)
      _ = _ := by ring

  refine ⟨hBounds.mono (fun _ h ↦ h.1),?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTend ?_ (hBounds.mono fun _ h ↦ h.2)
  exact Filter.Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg
        (crossoverRankOneMixedPhysicalScale_pos (δ:=1) zero_lt_one le_rfl (l n) (k n) 0 0 (by norm_num) (by norm_num)).le

end NHBandPoisson
