module

public import CrossoverArcRimTrace
public import NHBandPoisson.CrossoverFullRingShiftedTransport

/-! The cofactor and rim estimates applied to the count comparison
for the actual Poisson comparison pencils. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

theorem crossoverArcSampledSupport_eq_product (W L : ℕ) (S : Set ℝ) :
    crossoverArcSampledSupport W L S=
      (crossoverArcLatticeCut L S).product (Finset.univ : Finset (Fin W)) := by
  ext i
  simp [mem_crossoverArcSampledSupport]

theorem crossoverArcLatticeCut_partitionInterval {L q : ℕ} (hq : 0<q) (j : Fin q) :
    crossoverArcLatticeCut L (crossoverArcPartitionInterval j)=crossoverArcLatticePartition L q j := by
  ext i
  exact mem_crossoverArcLatticeCut.trans (mem_crossoverArcPartitionInterval_iff_lattice hq j i)

theorem crossoverArcPoissonCore_error_le
    {T r K J e δ d a b C c κ : ℝ} {q : ℕ}
    (hT : 0≤T) (hr : 0≤r) (hK : 0≤K) (hJ : 2≤J) (hδ : 0≤δ)
    (hd : 0≤d) (ha : 0≤a) (hb : 0≤b) (hC : 0≤C) (hc : c≤κ) (he : 0≤e) :
    let Z := Real.exp (-c*T*r)+δ
    b*((q:ℝ)*(d+K)*(e*Real.exp (-κ*T*r)+δ))*(14*Real.pi+4*Real.pi*Real.log J) +
      C*a*(1/J+2*(e*Real.exp (-κ*T*r)+δ))*(4*Real.pi*Real.log 2) ≤
      (b*(d+1)*(e+1)*(18*Real.pi)+C*a*(1+2*(e+1))*(4*Real.pi*Real.log 2))*
        (((q:ℝ)+1)*(1+K)*(1+Real.log J)*Z+1/J+r+Z) := by
  intro Z
  have hlog : 0≤Real.log J := Real.log_nonneg (by linarith)
  have hInv : 0≤1/J := by positivity
  have hZ : 0≤Z := by unfold Z; positivity
  have hExp := Real.exp_le_exp.mpr (by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc) hT) hr)
  have hE : e*Real.exp (-κ*T*r)+δ≤(e+1)*Z := by
    calc
      _ ≤ e*Real.exp (-c*T*r)+δ := add_le_add_left (mul_le_mul_of_nonneg_left hExp he) _
      _ ≤ _ := by unfold Z; nlinarith only [hδ, mul_nonneg he hδ,Real.exp_nonneg (-c*T*r)]
  have hD : d+K≤(d+1)*(1+K) := by nlinarith only [mul_nonneg hd hK]
  have hLog : 14*Real.pi+4*Real.pi*Real.log J≤(18*Real.pi)*(1+Real.log J) := by
    nlinarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le hlog]
  let A₀ := b*(d+1)*(e+1)*(18*Real.pi)
  let A₁ := C*a*(1+2*(e+1))*(4*Real.pi*Real.log 2)
  let L := ((q:ℝ)+1)*(1+K)*(1+Real.log J)*Z
  have hA₀ : 0≤A₀ := by unfold A₀; positivity
  have hA₁ : 0≤A₁ := by unfold A₁; positivity
  have hL : 0≤L := by unfold L; positivity
  have hq₁ : (q:ℝ)≤(q:ℝ)+1 := le_add_of_nonneg_right zero_le_one
  have h₀ : b*((q:ℝ)*(d+K)*(e*Real.exp (-κ*T*r)+δ))*(14*Real.pi+4*Real.pi*Real.log J)≤A₀*L := by
    calc
      _ ≤ b*(((q:ℝ)+1)*((d+1)*(1+K))*((e+1)*Z))*((18*Real.pi)*(1+Real.log J)) := by gcongr
      _ = _ := by unfold A₀ L; ring
  have h₁ : C*a*(1/J+2*(e*Real.exp (-κ*T*r)+δ))*(4*Real.pi*Real.log 2)≤A₁*(1/J+Z) := by
    have hB : 1/J+2*(e*Real.exp (-κ*T*r)+δ)≤(1+2*(e+1))*(1/J+Z) := by
      nlinarith only [hE,hZ,hInv,mul_nonneg he hInv]
    calc
      _ ≤ C*a*((1+2*(e+1))*(1/J+Z))*(4*Real.pi*Real.log 2) := by gcongr
      _ = _ := by unfold A₁; ring
  have hLs : L≤L+1/J+r+Z := by linarith only [hInv,hr,hZ]
  have hQs : 1/J+Z≤L+1/J+r+Z := by linarith only [hL,hr]
  exact (add_le_add (h₀.trans (mul_le_mul_of_nonneg_left hLs hA₀))
    (h₁.trans (mul_le_mul_of_nonneg_left hQs hA₁))).trans_eq (by rw [← add_mul])

theorem crossoverArcPoissonRim_error_le
    {T r K J δ M C c κ : ℝ} {q : ℕ}
    (hT : 0≤T) (hr : 0≤r) (hK : 0≤K) (hJ : 2≤J) (hδ : 0≤δ)
    (hM : 0≤M) (hC : 0≤C) (hc : c≤κ) :
    let Z := Real.exp (-c*T*r)+δ
    M*(Real.pi⁻¹*(16*r+C*Real.exp (-κ*T*r))+δ) ≤
      M*(Real.pi⁻¹*(16+C)+1)*
        (((q:ℝ)+1)*(1+K)*(1+Real.log J)*Z+1/J+r+Z) := by
  intro Z
  have hlog : 0≤Real.log J := Real.log_nonneg (by linarith)
  have hInv : 0≤1/J := by positivity
  have hZ : 0≤Z := by unfold Z; positivity
  have hL : 0≤((q:ℝ)+1)*(1+K)*(1+Real.log J)*Z := by positivity
  have hExp : Real.exp (-κ*T*r)≤Real.exp (-c*T*r) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hc) hT) hr)
  have hPow : Real.exp (-κ*T*r)≤r+Z := by
    unfold Z
    linarith only [hExp,hr,hδ]
  have hδ' : δ≤r+Z := by unfold Z; linarith only [hr,Real.exp_nonneg (-c*T*r)]
  calc
    _ ≤ M*(Real.pi⁻¹*(16*(r+Z)+C*(r+Z))+(r+Z)) := by
      gcongr
      linarith only [hZ]
    _ = M*(Real.pi⁻¹*(16+C)+1)*(r+Z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL,hInv]) (by positivity)

set_option maxHeartbeats 2800000 in
set_option linter.unusedVariables false in
theorem exists_eventually_crossoverArcPoissonRectangleRestriction
    (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁≤a₂) (hb : b₁≤b₂) :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2)
      (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
      (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
      {q : ℕ} (hq : 0<q) {r K J₀ δ : ℝ} (hr : 0<r) (hFit : 4*r<1/(q:ℝ))
      (hK : 0≤K) (hJ : 2≤J₀) (hδ : 0<δ),
      let D := planarClosedRectangle a₁ a₂ b₁ b₂
      let Z := Real.exp (-c*(3*τ/2)*r)+δ
      ∀ᶠ n in atTop,∃ hqL : q≤l n+1,∀ t : Fin q→ℂ,(∀ j,‖t j‖≤K) →
        let B := crossoverArcLatticePartition (l n+1) q
        let V j := crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j)
          (crossoverArcDiscreteInterval (l n) (crossoverArcReciprocalLength hq))
        let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
        (∫⁻ X,ENNReal.ofReal |(crossoverArcWindowEquationCount Finset.univ X
          (fun b ↦ -crossoverArcShiftProfile B t b) ε D:ℝ)-
            ∑ j,(crossoverArcShiftedWindowCount (V j) 0 ε D (X,t j):ℝ)|
          ∂matrixLaw (1+k n) (l n+1)) ≤
          ENNReal.ofReal (C*(q:ℝ)*(((q:ℝ)+1)*(1+K)*(1+Real.log J₀)*Z+1/J₀+r+Z)) := by
  classical
  obtain ⟨D_F,A_F,B_F,C_F,c_F,K_F,hD_F,hA_F,hB_F,hC_F,hc_F,hK_F,hFull⟩ :=
    exists_eventually_crossoverArcFullRingCore_rectangleComparison a₁ a₂ b₁ b₂ ha hb
  obtain ⟨D_A,A_A,B_A,C_A,c_A,K_A,hD_A,hA_A,hB_A,hC_A,hc_A,hK_A,hClosed⟩ :=
    exists_eventually_crossoverArcClosedArcCore_rectangleComparison a₁ a₂ b₁ b₂ ha hb
  obtain ⟨M,c_R,C_R,hM,hc_R,hC_R,hRim⟩ :=
    exists_eventually_crossoverArcPartitionRim_rectangleTraceMass a₁ a₂ b₁ b₂ ha hb
  let c := min c_F (min c_A c_R)
  let F := B_F*(D_F+1)*(K_F+1)*(18*Real.pi)+C_F*A_F*(1+2*(K_F+1))*(4*Real.pi*Real.log 2)
  let G := B_A*(D_A+1)*(K_A+1)*(18*Real.pi)+C_A*A_A*(1+2*(K_A+1))*(4*Real.pi*Real.log 2)
  let R := M*(Real.pi⁻¹*(16+C_R)+1)
  refine ⟨c,F+G+R+R,lt_min hc_F (lt_min hc_A hc_R),by unfold F G R; positivity,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio q hq r K J₀ δ hr hFit hK hJ hδ D Z
  let S := ((q:ℝ)+1)*(1+K)*(1+Real.log J₀)*Z+1/J₀+r+Z
  let P j := crossoverArcPartitionCore (q:=q) j r
  let Mj j := crossoverArcPartitionMiddle (q:=q) j r
  let Q j := crossoverArcPartitionInterval (q:=q) j
  let extra (n : ℕ) (j : Fin q) : Finset ℝ :=
    if hqL : q≤l n+1 then crossoverArcClosedExtraTimes hq hqL j else ∅
  let Qₙ n j := Q j ∪ ↑(extra n j)
  have hSize : ∀ᶠ n in atTop,q≤l n+1 := (hl.eventually_ge_atTop q).mono fun _ hn ↦ hn.trans (Nat.le_succ _)
  have hCard (n : ℕ) (j : Fin q) : (extra n j).card≤1 := by
    unfold extra
    split
    · exact card_crossoverArcClosedExtraTimes_le_one hq _ j
    · simp
  have hOff (j : Fin q) (n : ℕ) (x : ℝ) (hx : x∉extra n j) : x∈Qₙ n j ↔ x∈Q j := by
    simp [Qₙ,hx]
  have hDS (j : Fin q) := tendsto_crossoverArcMarkedMeshDiscrepancy_stepMark_of_agree_off
    l hl (fun n ↦ Qₙ n j) (Q j) (fun n ↦ extra n j) (fun n ↦ hCard n j) (hOff j)
  have hDR (j : Fin q) := tendsto_crossoverArcMarkedMeshDiscrepancy_stepMark_of_agree_off
    l hl (fun n ↦ Qₙ n j\P j) (Q j\P j) (fun n ↦ extra n j) (fun n ↦ hCard n j) (by
      intro n x hx
      change (x∈Qₙ n j ∧ x∉P j) ↔ (x∈Q j ∧ x∉P j)
      rw [hOff j n x hx])
  have hr₁ : r≤1/2 := by
    have hq' : (1:ℝ)≤q := by exact_mod_cast hq
    have hd := one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) hq'
    linarith only [hd,hFit]
  have hFr₀ : (frontier (Ico (0:ℝ) 1)).Countable := by
    rw [frontier_Ico zero_lt_one]
    exact ((finite_singleton _).insert _).countable
  have hFirst := Filter.eventually_all.mpr (fun j : Fin q ↦
    hFull hτ hT l k hl hk hLen hRatio hq j hr hFit hK hJ hδ)
  have hSecond := Filter.eventually_all.mpr (fun j : Fin q ↦
    hClosed hτ hT l k hl hk hLen hRatio hq j hr hFit hK hJ hδ)
  have hSelf (E : Set ℝ) : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n)
      (crossoverArcStepMark E) (crossoverArcStepMark E)) atTop (𝓝 0) := by
    simp only [crossoverArcMarkedMeshDiscrepancy_self]
    exact tendsto_const_nhds
  have hThird := Filter.eventually_all.mpr (fun j : Fin q ↦
    hRim hτ hT l k hl hk hLen hRatio j hr hr₁ hFit hK hδ (Ico 0 1) (fun _ ↦ Ico 0 1)
      (fun _ ↦ Q j\P j) measurableSet_Ico hFr₀
      (hSelf (Ico 0 1)) (hSelf (Q j\P j)))
  have hFourth := Filter.eventually_all.mpr (fun j : Fin q ↦
    hRim hτ hT l k hl hk hLen hRatio j hr hr₁ hFit hK hδ (Q j) (fun n ↦ Qₙ n j)
      (fun n ↦ Qₙ n j\P j) measurableSet_Ico (frontier_crossoverArcPartitionInterval_countable j)
      (hDS j) (hDR j))
  filter_upwards [hSize,hFirst,hSecond,hThird,hFourth] with n hqL hFirstN hSecondN hThirdN hFourthN
  refine ⟨hqL,?_⟩
  intro t ht B V ε
  let L := l n+1
  let Cj j := crossoverArcLatticeCut L (P j)
  let Kj j := crossoverArcLatticeCut L (Mj j)
  have hCK (j : Fin q) : Cj j⊆Kj j := crossoverArcLatticeCut_mono _ (crossoverArcPartitionCore_subset_middle j hr)
  have hKB (j : Fin q) : Kj j⊆B j := by
    change Kj j⊆crossoverArcLatticePartition L q j
    rw [← crossoverArcLatticeCut_partitionInterval hq]
    exact crossoverArcLatticeCut_mono _ (crossoverArcPartitionMiddle_subset j hr.le)
  have hKV (j : Fin q) : Kj j⊆V j :=
    (hKB j).trans (crossoverArcLatticePartition_subset_rotated_closed hq hqL j)
  have hDis := pairwiseDisjoint_crossoverArcLatticePartition L q
  have hCov (b : Fin L) : ∃ j,b∈B j := by
    have h : b∈(Finset.univ : Finset (Fin q)).biUnion B := by
      rw [show B=crossoverArcLatticePartition L q from rfl,biUnion_crossoverArcLatticePartition L q hq]
      exact Finset.mem_univ _
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    exact ⟨j,hj⟩
  have hε : ε≠0 := Complex.ofReal_ne_zero.mpr (by unfold crossoverArcIntervalMicroscopicScale; positivity)
  have hD : MeasurableSet D :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hCmp := lintegral_crossoverCountVectorCost_fullRingShifted_le_middleRestrictionTerms
    (by omega : 0<1+k n) (I:=Unit) B V Cj Kj hCK hKB hKV hDis hCov t hε (fun _ ↦ D) (fun _ ↦ hD)
  simp only [crossoverCountTransportCost,crossoverCountVectorCost,Fintype.sum_unique,
    sumCountVectors,Nat.cast_sum] at hCmp
  refine hCmp.trans ?_
  let shift := crossoverArcShiftProfile B t
  have hShiftBound (b : Fin L) : ‖shift b‖≤K := by
    obtain ⟨j,hj⟩ := hCov b
    unfold shift
    rw [crossoverArcShiftProfile_eq_of_mem B hDis t hj]
    exact ht j
  have hT₀ : 0≤3*τ/2 := by positivity
  have hS₀ : 0≤S := by unfold S Z; positivity [Real.log_nonneg (by linarith : 1≤J₀)]
  have hF₀ : 0≤F := by unfold F; positivity
  have hG₀ : 0≤G := by unfold G; positivity
  have hR₀ : 0≤R := by unfold R; positivity
  calc
    _ ≤ ∑ j : Fin q, (ENNReal.ofReal (F*S)+ENNReal.ofReal (G*S)+ENNReal.ofReal (R*S)+ENNReal.ofReal (R*S)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hFC := (hFirstN j t ht).trans (ENNReal.ofReal_le_ofReal
        (crossoverArcPoissonCore_error_le (q:=q) (c:=c) hT₀ hr.le hK hJ hδ.le hD_F hA_F hB_F hC_F
          (min_le_left _ _) hK_F))
      obtain ⟨hqL',hAC₀⟩ := hSecondN j
      have hAC₁ := crossoverArcPoissonCore_error_le (q:=1) (c:=c) hT₀ hr.le hK hJ hδ.le hD_A hA_A hB_A hC_A
        ((min_le_right _ _).trans (min_le_left _ _)) hK_A
      dsimp only at hAC₁
      simp only [Nat.cast_one,one_mul] at hAC₁
      have hLog : 0≤Real.log J₀ := Real.log_nonneg (by linarith)
      have hCArc : (1:ℝ)+1≤(q:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hq 1
      have hAS : ((1:ℝ)+1)*(1+K)*(1+Real.log J₀)*Z+1/J₀+r+Z≤S := by
        unfold S
        gcongr
      have hAC := (hAC₀ (t j) (ht j)).trans (ENNReal.ofReal_le_ofReal
        (hAC₁.trans (mul_le_mul_of_nonneg_left hAS hG₀)))
      have hRCore := ENNReal.ofReal_le_ofReal (crossoverArcPoissonRim_error_le (q:=q) (c:=c)
        hT₀ hr.le hK hJ hδ.le hM hC_R ((min_le_right _ _).trans (min_le_right _ _)))
      have hRF := (hThirdN j shift hShiftBound).trans hRCore
      have hRA := (hFourthN j (fun _ ↦ t j) (fun _ ↦ ht j)).trans hRCore
      have hRep : Qₙ n j = Q j ∪ ↑(crossoverArcClosedExtraTimes hq hqL j) := by simp [Qₙ,extra,hqL]
      simp only [crossoverArcSampledSupport_sdiff] at hRF hRA
      simp only [Q,crossoverArcSampledSupport_Ico_zero_one,crossoverArcSampledSupport_partitionInterval hq] at hRF
      simp only [hRep,Q,crossoverArcSampledSupport_partitionInterval_union_extra] at hRA
      refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
      · simpa only [norm_sub_rev,← ofReal_norm,crossoverArcSampledSupport_eq_product,P,Mj,Cj,Kj,L] using hFC
      · simpa only [norm_sub_rev,← ofReal_norm,crossoverArcSampledSupport_eq_product,P,Mj,Cj,Kj,L,V] using hAC
      · simpa only [crossoverArcSampledSupport_eq_product,P,Cj,L,B,shift] using hRF
      · simpa only [crossoverArcSampledSupport_eq_product,P,Cj,L,V] using hRA
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_add (mul_nonneg hF₀ hS₀) (mul_nonneg hG₀ hS₀),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hR₀ hS₀),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hR₀ hS₀),
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      unfold S
      ring

end NHBandPoisson
