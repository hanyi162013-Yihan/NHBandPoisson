module

public import NHBandPoisson.CrossoverPinnedRankOneMixedNormalizedDefect
public import NHBandPoisson.CrossoverRankOneRegularDeterminantLimit
public import NHBandPoisson.CrossoverRankOnePhysicalRegularWinding

/-! The normalized sum of all damaged sectors vanishes, including
the number of admissible windings and the dropped site. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

def crossoverPinnedRankOneMixedDefectSum (l k : ℕ) (a z : ℂ) (ε : ℝ)
    (Q : ℤ→(Fin l→ℝ×ℝ)→Matrix (((Fin 1×Fin 1)×Fin l)⊕(Fin 1×Fin 1)) ((Fin 1×Fin 1)×Fin l) ℂ) : ℝ :=
  ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
    ∑ D ∈ (Finset.univ : Finset (Fin (l+1))).powerset.erase ∅,
      (∫⁻ v,crossoverPinnedRankOneMixedDefectDensity ε D k a z m (Q m) v).toReal /
        crossoverRankOneMixedPhysicalScale l k a z

set_option maxHeartbeats 1900000 in
theorem crossoverRankOneMixedPhysicalScale_pos
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (l k : ℕ) (a z : ℂ)
    (ha : δ≤1-‖a‖^2) (hz : δ≤1-‖z‖^2) :
    0<crossoverRankOneMixedPhysicalScale l k a z := by
  let W := (k+1:ℝ)
  have hW : 0<W := by unfold W; positivity
  have hD : 0<‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖ :=
    norm_pos_iff.mpr (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1.ne_zero
  have hZ (b : ℂ) (hb : δ≤1-‖b‖^2) : 0<(ginibreScalarTangentPartition l (‖b‖^2) W).toReal := by
    rw [ginibreScalarTangentPartition_eq_lintegral_free]
    obtain ⟨h₀,h₁⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top (sq_nonneg ‖b‖)
      hδ hδ₁ (show ‖b‖^2≤1-δ by linarith only [hb]) hW l
    exact ENNReal.toReal_pos h₀ h₁
  have hZa := hZ a ha
  have hZz := hZ z hz
  change 0<((l+1:ℕ):ℝ)^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*
    (crossoverRadialGammaConstant k W (‖z‖^2))^(l+1)*_ * _
  unfold crossoverRadialGammaConstant
  positivity

set_option maxHeartbeats 2800000 in
theorem exists_tendsto_crossoverPinnedRankOneMixedDefectSum
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ d : ℝ, 0<ε₀ ∧ 0<d ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∀ (l k : ℕ→ℕ) (a z : ℕ→ℂ), Tendsto k atTop atTop →
      (∀ᶠ n in atTop, 3≤l n+1 ∧ δ≤1-‖a n‖^2 ∧ δ≤1-‖z n‖^2 ∧
        |‖z n‖^2-‖a n‖^2|≤d) →
      ∀ {T G S : ℝ}, 0<T → 0≤G → 0≤S →
      (∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤T*(k n+1:ℝ) ∧
        ((l n+1:ℕ):ℝ)*|‖z n‖^2-‖a n‖^2|≤G ∧
        ((l n+1:ℕ):ℝ)*‖z n-a n‖≤S) →
      let X := Fin 1×Fin 1
      let I (n : ℕ) := X×Fin (l n)
      ∀ Q : (n : ℕ)→ℤ→(Fin (l n)→ℝ×ℝ)→Matrix (I n⊕X) (I n) ℂ,
      (∀ᶠ n in atTop, ∀ (m : ℤ) (v : Fin (l n)→ℝ×ℝ),
        let b := Prod.fst ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) v
        Matrix.fromCols (Q n m v) (ginibreCycleFrameAdjoint (l n) (crossoverRankOnePhysicalFrame b)*
          ginibreCycleNormalColumns (l n))∈Matrix.unitaryGroup (I n⊕X) ℂ) →
      Tendsto (fun n ↦ crossoverPinnedRankOneMixedDefectSum (l n) (k n) (a n) (z n) ε (Q n)) atTop (𝓝 0) := by
  obtain ⟨ε₀,d,r,A,B,C₀,C,K,c,α,C₁,hε₀,hd,hr,hr',hA,hB,hC₀,hC,hK,hc,hc₁,hα,hC₁,N,H⟩ :=
    exists_crossoverPinnedRankOneMixedDefect_bounded hδ hδ₁
  refine ⟨ε₀,d,hε₀,hd,?_⟩
  intro ε hε l k a z hk hGeom T G S hT hG hS hCtrl X I Q hQ
  let L (n : ℕ) := l n+1
  let W (n : ℕ) := (k n+1:ℝ)
  let U (n : ℕ) := max (‖a n‖^2) (‖z n‖^2)
  let K' := max 1 (K*T)
  let M := A*Real.exp (C₀*(G+1)+B*S)
  let D₀ n := (Finset.univ : Finset (Fin (L n))).powerset.erase ∅
  let F (n j : ℕ) := crossoverScalarDefectMajorant (L n) (U n) (W n) ε δ c α C C₁ j
  have hW : Tendsto W atTop atTop := by
    have ht : Tendsto (fun j : ℕ ↦ (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := ht.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
    exact h.congr (fun n ↦ by simp only [Function.comp_apply,Nat.cast_succ,W])
  have hW₁ (n : ℕ) : 1≤W n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hBulk : ∀ᶠ n in atTop, U n≤1-δ := hGeom.mono fun n h ↦ max_le (by linarith only [h.2.1]) (by linarith only [h.2.2.1])
  have hAspect : ∀ᶠ n in atTop, (L n:ℝ)≤T*W n := hCtrl.mono fun _ h ↦ h.1
  have hTend := (tendsto_crossoverScalarDefectMajorant_width_weighted_sum W U L hW (B := C) (K := K') hT.le hδ hc hα
    hε.1 hC₁.le (show (0:ℝ)≤0 by norm_num) (le_max_left 1 (K*T)) hAspect hBulk 1 6).const_mul ((2*T+1)*M)
  simp only [pow_one,zero_mul,Real.exp_zero,mul_one,mul_zero] at hTend
  have hRad : ∀ᶠ n in atTop, T*(W n*r^(k n+1))≤1 := by
    have h := (tendsto_crossoverRadialGeometricWidth k hk hr hr').const_mul T
    rw [mul_zero] at h
    simpa only [W,Nat.cast_succ] using h.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hWide := (Real.tendsto_sqrt_atTop.comp hW).eventually_ge_atTop
    (max (4*C) (2/min (δ/9) c))
  have hMin : 0<min (δ/9) c := lt_min (by positivity) hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTend ?_ ?_
  · filter_upwards [hGeom] with n h
    have hScale := crossoverRankOneMixedPhysicalScale_pos hδ hδ₁ (l n) (k n) (a n) (z n) h.2.1 h.2.2.1
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg hScale.le
  · filter_upwards [hGeom,hCtrl,hQ,hRad,hWide,hW.eventually_ge_atTop (C/α),
      (tendsto_atTop.1 hk) N] with n hn hLn hQn hRn hSn hAn hN
    obtain ⟨hLen,ha,hz,hGap⟩ := hn
    obtain ⟨hLT,hGT,hST⟩ := hLn
    have hScale := crossoverRankOneMixedPhysicalScale_pos hδ hδ₁ (l n) (k n) (a n) (z n) ha hz
    have hWidth : C≤α*W n := ((div_le_iff₀ hα).mp hAn).trans_eq (mul_comm _ _)
    have hWidth' : 2≤min (δ/9) c*Real.sqrt (W n) :=
      ((div_le_iff₀ hMin).mp ((le_max_right _ _).trans hSn)).trans_eq (mul_comm _ _)
    have hExp : A*Real.exp (C₀*(L n:ℝ)*(|‖z n‖^2-‖a n‖^2|+r^(k n+1))+B*(L n:ℝ)*‖z n-a n‖)≤M := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
      have hR' : (L n:ℝ)*r^(k n+1)≤1 :=
        ((mul_le_mul_of_nonneg_right hLT (by positivity)).trans_eq (mul_assoc _ _ _)).trans hRn
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hGT hR') hC₀.le,
        mul_le_mul_of_nonneg_left hST hB.le]
    have hBase : K*(L n:ℝ)≤K'*W n := calc
      _ ≤ K*(T*W n) := mul_le_mul_of_nonneg_left hLT (zero_le_one.trans hK)
      _ = (K*T)*W n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (hW₁ n))
    have hCount : ((crossoverRankOneAdmissibleWindings (L n)).card:ℝ)≤(2*T+1)*W n := by
      rw [card_crossoverRankOneAdmissibleWindings,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      nlinarith only [hLT,hW₁ n]
    have hF (j : ℕ) : 0≤F n j := by
      have hu₁ : U n≤1-δ := max_le (by linarith only [ha]) (by linarith only [hz])
      have hu : 0≤1-U n := hδ.le.trans (by linarith only [hu₁])
      unfold F crossoverScalarDefectMajorant
      positivity
    have hLocal (m : ℤ) (D : Finset (Fin (L n))) :
        (∫⁻ v,crossoverPinnedRankOneMixedDefectDensity ε D (k n) (a n) (z n) m (Q n m) v).toReal /
          crossoverRankOneMixedPhysicalScale (l n) (k n) (a n) (z n)≤
          M*(((K'*W n)^6)^(D.card+1)*F n D.card) := by
      obtain ⟨_,h⟩ := H (k n) hN (l n) hLen (a n) (z n) ha hz hGap ε hε D m (Q n m)
        (hQn m) hWidth ((le_max_left _ _).trans hSn) hWidth'
      apply (div_le_iff₀ hScale).mpr
      refine h.trans ?_
      have hf := hF D.card
      have hKL : 0≤K*(L n:ℝ) := by positivity
      let M' := A*Real.exp (C₀*(L n:ℝ)*(|‖z n‖^2-‖a n‖^2|+r^(k n+1))+B*(L n:ℝ)*‖z n-a n‖)
      let U₀ := ((K*(L n:ℝ))^6)^(D.card+1)
      let U₁ := ((K'*W n)^6)^(D.card+1)
      have hProd : M'*U₀*F n D.card ≤ M*U₁*F n D.card := by
        unfold U₀ U₁
        gcongr
      let scale := crossoverRankOneMixedPhysicalScale (l n) (k n) (a n) (z n)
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

end NHBandPoisson
