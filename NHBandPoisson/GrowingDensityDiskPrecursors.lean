module

public import NHBandPoisson.GrowingDensityFromDiskExpansion
public import NHBandPoisson.GrowingDensityRadialDiskRate
public import NHBandPoisson.GrowingDensityDiskCorrection

/-! The model-specific inputs to the v64 reference-ring disk expansion.
The expansion then follows from the finite path response and moment estimates. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def growingDensityDiskGoodRadius (K : ℝ) (W : ℕ) : ℝ :=
  K*Real.sqrt (Real.log (2*(W:ℝ))/(W:ℝ))

def growingDensityDiskMomentRate (W : ℕ) : ℝ := (W:ℝ)^(-(1/40:ℝ))

/-- The disk comparison, good event and five clipped moment estimates at
one width and radius, using the two increments incident to the pin. -/
structure GrowingDensityRingDiskInputs (δ κ : ℝ) (W : ℕ) (q K L v₀ : ℝ) (b : ℝ→ℤ→ℝ) where
  length : ℕ
  law : ProbabilityMeasure (Fin (length+1)→ℝ)
  pin : ℤ
  left : Fin (length+1)
  right : Fin (length+1)
  left_offset : growingDensityPathOffset pin left = -1
  right_offset : growingDensityPathOffset pin right = 0
  prefactor : (Fin (length+1)→ℝ)→ℝ
  prefactor_measurable : Measurable prefactor
  prefactor_nonneg : ∀ x, -1≤prefactor x
  good : Set (Fin (length+1)→ℝ)
  good_measurable : MeasurableSet good
  good_box : ∀ x∈good, |x left|≤growingDensityDiskGoodRadius K W ∧ |x right|≤growingDensityDiskGoodRadius K W
  good_margin : ∀ x∈good, growingDensityLocalTilt q (x left) (x right) 1≤1-δ/4
  good_prefactor : ∀ x∈good, |prefactor x-v₀|≤L*growingDensityDiskMomentRate W
  bad_probability : (law : Measure _).real goodᶜ≤L*(W:ℝ)^(-(6:ℝ))
  disk_comparison :
    |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q-
      (∫ x,growingDensityRadialBetaResponse (W-2) (prefactor x)
        (growingDensityLocalTilt q (x left) (x right) 1) ∂(law : Measure _))|≤L*(W:ℝ)^(-(5:ℝ))
  means :
    let Y := growingDensityClippedPath (n:=length+1) pin
    ∀ j ∈ ({(-1:ℤ),0}:Set ℤ),
      |growingDensityClippedMean (law : Measure _) W Y j-growingDensityFrozenMean b q j|≤
        L*growingDensityDiskMomentRate W
  second_moments :
    let Y := growingDensityClippedPath (n:=length+1) pin
    ∀ j∈({(-1:ℤ),0}:Set ℤ), ∀ k∈({(-1:ℤ),0}:Set ℤ),
      |growingDensityClippedSecondMoment (law : Measure _) W Y j k-growingDensityHessianGreen q (j-k)|≤
        L*growingDensityDiskMomentRate W

/-- Uniform model-specific inputs to the disk expansion. The frozen
coefficients are shared by all widths for the chosen bulk margin. -/
def GrowingWidthRingDiskPrecursors : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ κ₀>0,
    ∃ κ≥κ₀, ∃ K≥0, ∃ M≥0, ∃ L≥0, ∃ S≥0, ∃ v : ℝ→ℝ, ∃ b : ℝ→ℤ→ℝ,
      (∀ q∈Icc (0:ℝ) (1-δ/2), |v q|≤M) ∧
      (∀ q∈Icc (0:ℝ) (1-δ/2), ∀ j, |b q j|≤M) ∧
      (∀ q∈Icc (0:ℝ) (1-δ/2), ∀ t∈Icc (0:ℝ) (1-δ/2), |v t-v q|≤S*|t-q|) ∧
      (∀ q∈Icc (0:ℝ) (1-δ/2), ∀ t∈Icc (0:ℝ) (1-δ/2), ∀ j, |b t j-b q j|≤S*|t-q|) ∧
      (∀ᶠ W : ℕ in atTop, ∀ q∈Icc (0:ℝ) (1-δ/2),
        Nonempty (GrowingDensityRingDiskInputs δ κ W q K L (v q) b))

private theorem eventually_growingDensityDiskMomentRate_mul_le_one (C : ℝ) :
    ∀ᶠ W : ℕ in atTop, C*growingDensityDiskMomentRate W≤1 := by
  have h : Tendsto growingDensityDiskMomentRate atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/40)).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun W ↦ C*growingDensityDiskMomentRate W) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul C
  exact (h'.eventually (eventually_lt_nhds (zero_lt_one' ℝ))).mono (fun _ hw ↦ hw.le)

set_option maxHeartbeats 1850000 in
theorem growingWidthRingDiskExpansion_of_precursors (h : GrowingWidthRingDiskPrecursors) :
    GrowingWidthRingDiskExpansion := by
  intro δ hδ hδ₁ κ₀ hκ₀
  obtain ⟨κ,hκ,K,hK,M,hM,L,hL,S,hS,v,b,hv,hb,hvLip,hbLip,hModel⟩ := h δ hδ hδ₁ κ₀ hκ₀
  have hδ₂ : 0<δ/2 := by positivity
  have hδ₂' : δ/2≤1 := by linarith
  have hδ₄ : 0<δ/4 := by positivity
  obtain ⟨B,hB,hLip⟩ := exists_growingDensityDiskCorrection_lipschitz hδ₂ hδ₂' hM hS v b
    hv hb hvLip hbLip
  obtain ⟨C,hC,D,hD,hExp⟩ := exists_growingDensityRadialBetaDisk_expansion_error hδ₄ hM
  let R := 2*((2:ℝ)^(1/8:ℝ))*K
  let E := C*R^3+3*D+(C+1)*(M+2/(δ/4)^2)*R+(11+M+1/(δ/4))*L
  let A := max E L
  let χ := growingDensityDiskCorrection v b (-1) 0
  refine ⟨κ,hκ,A,hL.trans (le_max_right _ _),B,hB,χ,hLip (-1) 0,?_⟩
  have hWidth : ∀ᶠ W : ℕ in atTop, 8/δ≤(W:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8/δ))
  filter_upwards [hModel,hWidth,eventually_ge_atTop (2:ℕ),
    eventually_growingDensityDiskMomentRate_mul_le_one L,
    eventually_growingDensityDiskMomentRate_mul_le_one R] with W hData hWide hW hLrate hRrate
  intro q hq
  obtain ⟨data⟩ := hData q hq
  let w : ℝ := W
  let n := W-2
  have hSize : (n:ℝ)+2=w := by
    dsimp only [n,w]
    rw [Nat.cast_sub hW]
    norm_num
  have hw : 1≤w := by unfold w; exact_mod_cast (show 1≤W by omega)
  have hSize' : 2≤(δ/4)*((n:ℝ)+2) := by
    rw [hSize]
    have hh := (div_le_iff₀ hδ).mp hWide
    linarith
  let η := growingDensityDiskGoodRadius K W
  let ε := L*growingDensityDiskMomentRate W
  let eDisk := L*w^(-(5:ℝ))
  obtain ⟨hη,hEta,_⟩ := growingDensityMoment_box_scale hw hK
  have hη₁ : η≤1 := hEta.trans hRrate
  have hε : 0≤ε := by unfold ε growingDensityDiskMomentRate; positivity
  have hqδ : q≤1-δ/4 := hq.2.trans (by linarith)
  have hl : (-1:ℤ) ∈ ({(-1:ℤ),0}:Set ℤ) := by simp
  have hr : (0:ℤ) ∈ ({(-1:ℤ),0}:Set ℤ) := by simp
  have hFinite := hExp (n:=n) (data.law : Measure _) (q:=q) (η:=η) (σ:=ε)
    (εMean:=ε) (εCov:=ε) (eDisk:=eDisk) (v₀:=v q)
    (F:=ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q)
    (ml:=growingDensityFrozenMean b q (-1)) (mr:=growingDensityFrozenMean b q 0)
    hq.1 hqδ hSize' hη hη₁ hε hLrate (hv q hq)
    data.pin data.left data.right data.prefactor data.prefactor_measurable data.prefactor_nonneg
    data.good data.good_measurable data.good_box data.good_margin data.good_prefactor
  dsimp only at hFinite
  rw [hSize,data.left_offset,data.right_offset,sub_zero] at hFinite
  have hFin := hFinite data.disk_comparison (data.means _ hl) (data.means _ hr)
    (by simpa only [sub_self] using data.second_moments _ hl _ hl)
    (by simpa only [sub_zero] using data.second_moments _ hl _ hr)
    (by simpa only [sub_self] using data.second_moments _ hr _ hr)
  have hRate := growingDensityRadialDisk_errorBudget_le (q:=q) (δ:=δ/4)
    (K:=K) (C:=C) (D:=D) (M:=M) hq.1 hw hδ₄ hK hC hD hM hL
    data.bad_probability (le_refl eDisk) (le_refl ε) (le_refl ε) (le_refl ε)
  have hw5 : w^(-(5:ℝ))=w⁻¹^5 := by
    rw [Real.rpow_neg (zero_le_one.trans hw),show (5:ℝ)=((5:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,inv_pow]
  have hR5 : 0≤w^(-(5:ℝ)) := by positivity
  have hMain := hFin.trans hRate
  change |ringSpectralDiskFraction W (growingDensityReferenceRingBlocks κ W) q-(q+χ q/w)|≤_
  calc
    _ ≤ q*E*w^(-(41/40:ℝ))+L*w^(-(5:ℝ)) := hMain
    _ ≤ A*(q*w^(-(41/40:ℝ))+w⁻¹^5) := by
      rw [← hw5]
      calc
        _ = E*(q*w^(-(41/40:ℝ)))+L*w^(-(5:ℝ)) := by ring
        _ ≤ A*(q*w^(-(41/40:ℝ)))+A*w^(-(5:ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg hq.1 (Real.rpow_nonneg (zero_le_one.trans hw) _)))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hR5)
        _ = _ := by ring

theorem growingWidthBulkDensityRate_of_diskPrecursors (h : GrowingWidthRingDiskPrecursors) :
    GrowingWidthBulkDensityRate bulkMeanDensityLimit :=
  growingWidthBulkDensityRate_of_ringDiskExpansion (growingWidthRingDiskExpansion_of_precursors h)

end NHBandPoisson
