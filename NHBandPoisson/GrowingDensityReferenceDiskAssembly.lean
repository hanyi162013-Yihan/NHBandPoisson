module

public import NHBandPoisson.GrowingDensityActualPinnedDiskInputs
public import NHBandPoisson.GrowingDensityReferenceGoodBoxGeometry
public import NHBandPoisson.GrowingDensityReferenceBetaDisk

/-! Assembly of the v64 reference-ring disk expansion from the local
branch ratio and score profiles on the actual concentrated event. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

/-- The two local prefactor estimates needed on the concentrated event. -/
def GrowingDensityReferenceDiskLocalEstimates (δ κ K L : ℝ)
    (v : ℝ→ℝ) (b : ℝ→ℤ→ℝ) (k : ℕ) (q : ℝ) : Prop :=
  let W := k+2
  let r := (growingDensityReferencePin κ (0:Fin W)).1
  let p := growingDensityMomentPadding (δ/2) W
  let good := growingDensityPinnedGoodEvent (δ/2) (growingDensityDiskGoodRadius K W)
  ∀ y∈good,
    |growingDensityPinnedBranchRatio k r q y-v q|≤L*growingDensityDiskMomentRate W ∧
    ∀ a, (growingDensityPathOffset r.val a).natAbs≤2*p+2 →
      |deriv (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k r q
        (openPathCoordinateShift y a t))) 0-b q (growingDensityPathOffset r.val a)|≤
        L*growingDensityDiskMomentRate W

/-- Uniform frozen profiles and local approximation on the reference path. -/
def GrowingWidthRingDiskLocalProfiles : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ κ₀>0, ∀ K≥0,
    ∃ κ≥κ₀, ∃ M≥0, ∃ L≥0, ∃ S≥0, ∃ v : ℝ→ℝ, ∃ b : ℝ→ℤ→ℝ,
      (∀ q∈Icc (0:ℝ) (1-δ/2), |v q|≤M) ∧
      (∀ q∈Icc (0:ℝ) (1-δ/2), ∀ j, |b q j|≤M) ∧
      (∀ q∈Icc (0:ℝ) (1-δ/2), ∀ t∈Icc (0:ℝ) (1-δ/2), |v t-v q|≤S*|t-q|) ∧
      (∀ q∈Icc (0:ℝ) (1-δ/2), ∀ t∈Icc (0:ℝ) (1-δ/2), ∀ j, |b t j-b q j|≤S*|t-q|) ∧
      ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
        GrowingDensityReferenceDiskLocalEstimates δ κ K L v b k q

theorem eventually_growingDensityDiskGoodRadius_lt {K ε : ℝ} (hK : 0≤K) (hε : 0<ε) :
    ∀ᶠ W : ℕ in atTop, growingDensityDiskGoodRadius K W<ε := by
  let D := 2*((2:ℝ)^(1/8:ℝ))*K
  have hLim : Tendsto (fun W : ℕ ↦ D*(W:ℝ)^(-(1/40:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/40)).comp
      tendsto_natCast_atTop_atTop).const_mul D
  filter_upwards [eventually_ge_atTop (1:ℕ),hLim.eventually_lt_const hε] with W hW h
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  exact (growingDensityMoment_box_scale hw hK).2.1.trans_lt h

set_option maxHeartbeats 2100000 in
theorem growingWidthRingDiskPrecursors_of_localProfiles (h : GrowingWidthRingDiskLocalProfiles) :
    GrowingWidthRingDiskPrecursors := by
  intro δ hδ hδ₁ κ₀ hκ₀
  have hδ₂ : 0<δ/2 := by positivity
  have hδ₂' : δ/2≤1 := by linarith
  obtain ⟨d,K,C,hK,hC,hGood⟩ :=
    eventually_growingDensityPinnedMarginal_goodEvent hδ₂ hδ₂' (by norm_num : (0:ℝ)≤6)
  obtain ⟨κ₁,hκ₁,E,hE,hCompare⟩ := exists_growingDensityReferenceRing_diskFraction_betaMarginal_error hδ₂ hδ₂'
  let K' := K+Real.log 20
  have hK' : 0≤K' := by unfold K'; linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤20)]
  obtain ⟨κ,hκ,M,hM,L,hL,S,hS,v,b,hv,hb,hvLip,hbLip,hLocal⟩ :=
    h δ hδ hδ₁ (max κ₀ κ₁) (hκ₀.trans_le (le_max_left _ _)) K hK.le
  have hκ₀' : κ₀≤κ := (le_max_left _ _).trans hκ
  have hκ₁' : κ₁≤κ := (le_max_right _ _).trans hκ
  have hκ' : 0<κ := hκ₀.trans_le hκ₀'
  let L₀ := max L (max C E)
  have hL₀ : 0≤L₀ := hL.trans (le_max_left _ _)
  have hLL : L≤L₀ := le_max_left _ _
  have hCL : C≤L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hEL : E≤L₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨L₁,hL₁,hFinite⟩ := exists_growingDensityActualPinnedDiskInputs hδ hδ₁.le hK'
    (show 0≤M+L₀ by positivity) hM hL₀
  refine ⟨κ,hκ₀',K',hK',M,hM,L₁,hL₀.trans hL₁,S,hS,v,b,hv,hb,hvLip,hbLip,?_⟩
  let A := (14+(δ/2)/1000)/((δ/2)/1000)
  have hA : 0≤A := by unfold A; positivity
  obtain ⟨T,hT,hTaylor⟩ := exists_growingDensityLocalTilt_taylor_error
  let ε := min 1 (δ/(4*(T+1)))
  have hε : 0<ε := by unfold ε; positivity
  have hScale : Tendsto (fun k : ℕ ↦ k+2) atTop atTop := tendsto_add_atTop_nat 2
  have hCast : Tendsto (fun k : ℕ ↦ ((k+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hScale
  have hLog : ∀ᶠ k : ℕ in atTop, 1≤Real.log (2*((k+2:ℕ):ℝ)) :=
    (Real.tendsto_log_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr hCast)).eventually_ge_atTop 1
  have hWide : ∀ᶠ k : ℕ in atTop, 24/δ≤((k+2:ℕ):ℝ) := hCast.eventually_ge_atTop _
  have hPart : ∀ᶠ k : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
      Nonempty (GrowingDensityRingDiskInputs δ κ (k+2) q K' L₁ (v q) b) := by
    filter_upwards [hGood,hLocal,hLog,hWide,
      hScale.eventually (eventually_growingDensityReferenceMomentPadding_withDepth hδ₂ hκ' hA (2*d)),
      hScale.eventually (eventually_growingDensityReferencePathBonds_le_sq hκ'),
      hScale.eventually (eventually_growingDensityDiskGoodRadius_lt hK' hε)] with
      k hGood hLocal hLog hWide hPadDepth hPathLength hRadius
    intro q hq
    let W := k+2
    let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
    let r : Fin (2*R+1) := (growingDensityReferencePin κ (0:Fin W)).1
    let p := growingDensityMomentPadding (δ/2) W
    let D := ⌈A*Real.log (2*(W:ℝ))⌉₊
    let η := growingDensityDiskGoodRadius K' W
    let cutoff := growingDensityDiskGoodRadius K W
    have hR : r.val=R := rfl
    have hp : 2*p+3+D+2*d≤R := hPadDepth
    have hW : (W:ℝ)=(k:ℝ)+2 := by unfold W; push_cast; rfl
    have hw : 1≤(W:ℝ) := by rw [hW]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hWide' : 12≤(δ/2)*((k:ℝ)+2) := by
      have hs := (div_le_iff₀ hδ).mp hWide
      change (24:ℝ)≤(W:ℝ)*δ at hs
      rw [hW] at hs
      linarith
    have hη : 0≤η := mul_nonneg hK' (Real.sqrt_nonneg _)
    have hη₁ : η<1 := hRadius.trans_le (min_le_left _ _)
    have hηT : (T+1)*η≤δ/4 := by
      have hSmall : η≤δ/(4*(T+1)) := hRadius.le.trans (min_le_right _ _)
      have ht := (le_div_iff₀ (by positivity : 0<4*(T+1))).mp hSmall
      linarith
    have hNonneg (a : ℝ) : 0≤(W:ℝ)^a := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hRate : growingDensityDiskMomentRate W≤1 := by
      simpa only [growingDensityDiskMomentRate,Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hw (by norm_num : (-(1/40:ℝ))≤0)
    have hPack : ∀ {m : ℕ} (s : Fin (m+1)),
        m=2*s.val → 2*p+3+D+2*d≤s.val → (m:ℝ)≤(W:ℝ)^2 →
        (∀ y∈growingDensityPinnedGoodEvent (δ/2) cutoff,
          |growingDensityPinnedBranchRatio k s q y-v q|≤L*growingDensityDiskMomentRate W ∧
          ∀ a, (growingDensityPathOffset s.val a).natAbs≤2*p+2 →
            |deriv (fun t ↦ Real.log (growingDensityPinnedMarginalPrefactor k s q
              (openPathCoordinateShift y a t))) 0-b q (growingDensityPathOffset s.val a)|≤
              L*growingDensityDiskMomentRate W) →
        |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q-
          (∫ y,growingDensityPinnedConditionalDiskResponse k s q y
            ∂growingDensityPinnedMarginalMeasure k s q)|≤E*(W:ℝ)⁻¹^5 →
        Nonempty (GrowingDensityRingDiskInputs δ κ W q K' L₁ (v q) b) := by
      intro m s hs hsp hLen hloc hDisk
      cases m with
      | zero => omega
      | succ n =>
        let good := growingDensityPinnedGoodEvent (n:=n+1) (δ/2) cutoff
        have hDepth : 2*p+3+D≤s.val := by omega
        have hTailPad : s.val+2*d+3≤n+1 := by omega
        have hGoodTail := (hGood s hTailPad q hq (by simpa only [hW] using hLen)).2.2
        rw [← hW] at hGoodTail
        change (growingDensityPinnedMarginalMeasure k s q).real goodᶜ≤C*(W:ℝ)^(-(6:ℝ)) at hGoodTail
        have hBox (a : Fin (n+1)) (ha : (growingDensityPathOffset s.val a).natAbs≤2*p+2)
            (y : Fin (n+1)→ℝ) (hy : y∈good) : |y a|≤η := by
          have hInt := le_pathBondDepth_of_centeredMomentWindow s hs hDepth a ha
          have hReal : (D:ℝ)≤(pathBondDepth a:ℝ) := by exact_mod_cast hInt
          exact abs_le_of_mem_growingDensityPinnedGoodEvent hδ₂ hK.le hw hLog hy a
            ((Nat.le_ceil _).trans hReal)
        have hScore (a : Fin (n+1)) (ha : (growingDensityPathOffset s.val a).natAbs≤2*p+2)
            (y : Fin (n+1)→ℝ) (hy : y∈good) :
            |growingDensityPinnedMarginalScore k s q a y-b q (growingDensityPathOffset s.val a)|≤
              L₀*growingDensityDiskMomentRate W := by
          unfold growingDensityPinnedMarginalScore
          rw [growingDensityPartialDeriv_eq_coordinate_deriv _ _ _
            (differentiableAt_log_growingDensityPinnedMarginalPrefactor_coordinate k s hδ₂ hq hWide' y a 0)]
          exact ((hloc y hy).2 a ha).trans (mul_le_mul_of_nonneg_right hLL (hNonneg _))
        have hBound (a : Fin (n+1)) (ha : (growingDensityPathOffset s.val a).natAbs≤2*p+2)
            (y : Fin (n+1)→ℝ) (hy : y∈good) :
            |growingDensityPinnedMarginalScore k s q a y|≤M+L₀ := by
          let f := growingDensityPinnedMarginalScore k s q a y
          let e := b q (growingDensityPathOffset s.val a)
          calc
            |f|=|(f-e)+e| := by rw [sub_add_cancel]
            _ ≤ |f-e|+|e| := abs_add_le _ _
            _ ≤ L₀+M := add_le_add ((hScore a ha y hy).trans
              (mul_le_of_le_one_right hL₀ hRate)) (hb q hq _)
            _ = M+L₀ := add_comm _ _
        have hTilt (y : Fin (n+1)→ℝ) (hy : y∈good) :
            growingDensityIncrementTilt s q y≤1-δ/4 := by
          obtain ⟨l,t,hl,ht,hlo,hto⟩ := exists_growingDensityCenteredIncidentBonds s hs (by omega)
          rw [growingDensityIncrementTilt_eq_incident_localTilt s l t hl ht q y]
          have hi := (hTaylor q (y l) (y t) η hq.1 hη hη₁.le
            (hBox l (by rw [hlo]; simp) y hy) (hBox t (by rw [hto]; simp) y hy)).1
          have hq₁ : q≤1 := hq.2.trans (by linarith)
          have h' : (T+1)*q*η≤(T+1)*η := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hq₁ (by positivity : 0≤T+1)) hη
          linarith [((le_abs_self _).trans hi).trans (h'.trans hηT),hq.2]
        have hW5 : (W:ℝ)^(-(5:ℝ))=(W:ℝ)⁻¹^5 := by
          rw [Real.rpow_neg (Nat.cast_nonneg _),show (5:ℝ)=((5:ℕ):ℝ) by norm_num,
            Real.rpow_natCast,inv_pow]
        refine hFinite k κ s q (v q) b hq hWide' (hb q hq) good
          (measurableSet_growingDensityPinnedGoodEvent (n+1) (δ/2) cutoff) hs
          (show 2*p+3≤s.val by omega) hη₁
          (hGoodTail.trans (mul_le_mul_of_nonneg_right hCL (hNonneg _))) hBox hBound hScore hTilt
          (fun y hy ↦ (hloc y hy).1.trans (mul_le_mul_of_nonneg_right hLL (hNonneg _))) ?_
        rw [← hW5] at hDisk
        exact hDisk.trans (mul_le_mul_of_nonneg_right hEL (hNonneg _))
    exact hPack r (by rw [hR]) (by simpa only [hR] using hp)
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hPathLength)
      (hLocal q hq) (hCompare κ hκ₁' k hWide' q hq)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 hPart
  filter_upwards [eventually_ge_atTop (k₀+2)] with W hW
  have hEq : W-2+2=W := Nat.sub_add_cancel (by omega)
  simpa only [hEq] using hk₀ (W-2) (by omega)

theorem growingWidthBulkDensityRate_of_localProfiles (h : GrowingWidthRingDiskLocalProfiles) :
    GrowingWidthBulkDensityRate bulkMeanDensityLimit :=
  growingWidthBulkDensityRate_of_diskPrecursors (growingWidthRingDiskPrecursors_of_localProfiles h)

end NHBandPoisson
