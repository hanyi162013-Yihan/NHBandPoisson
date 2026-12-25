module

public import NHBandPoisson.RingGibbsGaussianTilt
public import NHBandPoisson.QuadraticRingIncrementCubeTail

/-! A finite-size total-variation comparison between the nonlinear
Gibbs reference law and its quadratic ring Gaussian approximation. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem normalize_eq_of_probability_smul {X : Type*} [MeasurableSpace X] [Nonempty X]
    (M : FiniteMeasure X) (P : ProbabilityMeasure X) {c : ℝ≥0∞}
    (hP : (P : Measure X) = c • (M : Measure X)) : M.normalize = P := by
  have hOne : c*(M : Measure X) univ = 1 := by
    have h := congrArg (fun μ : Measure X ↦ μ univ) hP
    simpa only [measure_univ,Measure.smul_apply,smul_eq_mul] using h.symm
  have hMass : (M : Measure X) univ ≠ 0 := by
    intro h
    simp only [h,mul_zero,zero_ne_one] at hOne
  have hM : M ≠ 0 := by
    intro h
    apply hMass
    rw [h]
    rfl
  have hC : c = ((M : Measure X) univ)⁻¹ := by
    calc
      c = c*((M : Measure X) univ*((M : Measure X) univ)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hMass (measure_ne_top _ _),mul_one]
      _ = _ := by rw [← mul_assoc,hOne,one_mul]
  apply ProbabilityMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero M hM,hP,hC]
  change ((M.mass⁻¹ : ℝ≥0):ℝ≥0∞) • (M : Measure X) = _
  have hN : M.mass ≠ 0 := by rw [← ENNReal.coe_ne_zero,M.ennreal_mass]; exact hMass
  rw [ENNReal.coe_inv hN,M.ennreal_mass]

def pinnedRingGibbsProbabilityLaw (k : ℕ) (q W : ℝ) (H : RingIncrements (k+1) → ℝ)
    (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞) :
    ProbabilityMeasure (RingIncrements (k+1)) :=
  FiniteMeasure.normalize (⟨(pinnedIncrementMeasure k).withDensity (gibbsWeight q W H),
    isFiniteMeasure_withDensity hFin⟩ : FiniteMeasure (RingIncrements (k+1)))

theorem toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt {q δ W L : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) (hgap : L < W/2)
    (k : ℕ) {H : RingIncrements (k+1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
    (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞) :
    (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1))) =
      (quadraticRingGaussianIncrementLaw q W k : Measure (RingIncrements (k+1))).tilted
        (ringGibbsLogRatio q W H) := by
  let Q : Measure (RingIncrements (k+1)) := quadraticRingGaussianIncrementLaw q W k
  let M : FiniteMeasure (RingIncrements (k+1)) := ⟨(pinnedIncrementMeasure k).withDensity (gibbsWeight q W H),
    isFiniteMeasure_withDensity hFin⟩
  obtain ⟨hI,c,_,_,hQ⟩ := ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hW hgap k hH hLip
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let _ : NeZero Q := ⟨IsProbabilityMeasure.ne_zero Q⟩
  let P : ProbabilityMeasure (RingIncrements (k+1)) :=
    ⟨Q.tilted (ringGibbsLogRatio q W H),isProbabilityMeasure_tilted hI⟩
  change (M.normalize : Measure (RingIncrements (k+1))) = (P : Measure (RingIncrements (k+1)))
  exact congrArg ProbabilityMeasure.toMeasure (normalize_eq_of_probability_smul M P hQ)

theorem score_radius_gaussian_tail_exponent_le {δ W L u : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hW : 0 < W) (hL : 0 ≤ L) (hu : 0 ≤ u) :
    u ≤ W*(2*δ/9)*(gibbsIncrementRadius δ W L u)^2/2 := by
  let R := gibbsIncrementRadius δ W L u
  let v := Real.sqrt (28*u/W)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv₂ : v^2 = 28*u/W := Real.sq_sqrt (by positivity)
  have hR : v ≤ δ*R := by
    have hNonneg : 0 ≤ 2*L/W := by positivity
    have hEq : δ*R = 1000*(2*L/W+v) := by
      unfold R gibbsIncrementRadius v
      field_simp
    rw [hEq]
    linarith only [hNonneg,hv]
  have hR₂ := pow_le_pow_left₀ hv hR 2
  rw [hv₂,mul_pow] at hR₂
  have hδ₂ : δ^2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ')]
  have h := hR₂.trans (mul_le_mul_of_nonneg_right hδ₂ (sq_nonneg R))
  have h' := (div_le_iff₀ hW).mp h
  change u ≤ W*(2*δ/9)*R^2/2
  nlinarith only [h',hu]

set_option maxHeartbeats 6600000 in
theorem measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le {q δ W L u : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W)
    (hL : 0 ≤ L) (hgap : L < W/2) (hu : 0 ≤ u)
    (hsmall : 2*(2*L/W+Real.sqrt (28*u/W)) ≤ 1/4)
    (k : ℕ) (hk : 2 ≤ k+1) {H : RingIncrements (k+1) → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
    (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞) :
    (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1))).real
      (incrementCube (k+1) (gibbsIncrementRadius δ W L u))ᶜ ≤
      2*((k+1:ℕ):ℝ)*Real.exp (-u) := by
  let R := gibbsIncrementRadius δ W L u
  let A := incrementCube (k+1) R
  let P : Measure (RingIncrements (k+1)) := pinnedRingGibbsProbabilityLaw k q W H hFin
  let α := pinnedIncrementMeasure k
  let g := gibbsWeight q W H
  let e := 2*((k+1:ℕ):ℝ)*Real.exp (-u)
  have hP := toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hW hgap k hH hLip hFin
  obtain ⟨_,c,_,_,h⟩ := ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hW hgap k hH hLip
  have hP' : P = c • α.withDensity g := hP.trans h
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hOne : c*(∫⁻ y,g y ∂α) = 1 := by
    have h := congrArg (fun ν : Measure (RingIncrements (k+1)) ↦ ν univ) hP'
    rw [measure_univ,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h.symm
  have hSet : {y : RingIncrements (k+1) | ∃ i, R < |y.val i|} = Aᶜ := by
    ext y
    change (∃ i, R < |y.val i|) ↔ ¬∀ i, |y.val i| ≤ R
    simp only [not_forall,not_le]
  have hTail := gibbs_increment_maxTail_le hδ hq hBulk hW hL hk α hH hLip hu hsmall
  change (∫⁻ y in {y : RingIncrements (k+1) | ∃ i, R < |y.val i|},g y ∂α) ≤
    ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-u))*∫⁻ y,g y ∂α at hTail
  rw [hSet] at hTail
  have hE : ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-u)) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold e
    ring
  rw [hE] at hTail
  have hBound : P Aᶜ ≤ ENNReal.ofReal e := by
    rw [hP',Measure.smul_apply,smul_eq_mul,withDensity_apply _ (measurableSet_incrementCube _ _).compl]
    calc
      _ ≤ c*(ENNReal.ofReal e*∫⁻ y,g y ∂α) := by gcongr
      _ = _ := by rw [mul_left_comm,hOne,mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
    (ENNReal.toReal_ofReal (by unfold e; positivity))

set_option maxHeartbeats 7000000 in
theorem exists_tvDist_pinnedRingGibbsProbabilityLaw_le :
    ∃ C > (0:ℝ), ∀ {q δ W L u : ℝ} (_hq : 0 ≤ q) (_hδ : 0 < δ) (_hδ' : δ ≤ 1)
      (_hBulk : q ≤ 1-δ) (_hW : 0 < W) (_hL : 0 ≤ L) (_hgap : L < W/2) (_hu : 0 ≤ u)
      (_hsmall : 2*(2*L/W+Real.sqrt (28*u/W)) ≤ 1/4)
      (k : ℕ) (_hk : 2 ≤ k+1) {H : RingIncrements (k+1) → ℝ} (_hH : Measurable H)
      (_hLip : ∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|)
      (hFin : (∫⁻ y, gibbsWeight q W H y ∂pinnedIncrementMeasure k) ≠ ∞),
      let r := gibbsIncrementRadius δ W L u
      let d := C*W*((k+1:ℕ):ℝ)*r^3+L*((k+1:ℕ):ℝ)*r
      let e := 2*((k+1:ℕ):ℝ)*Real.exp (-u)
      r ≤ 1 → e < 1 →
      tvDist (pinnedRingGibbsProbabilityLaw k q W H hFin : Measure (RingIncrements (k+1)))
        (quadraticRingGaussianIncrementLaw q W k : Measure _) ≤
        2*(Real.exp (2*d)/(1-e)-1)+4*e := by
  obtain ⟨C,hC,hEnergy⟩ := exists_gibbs_logWeight_sub_quadratic_bound
  refine ⟨C,hC,?_⟩
  intro q δ W L u hq hδ hδ' hBulk hW hL hgap hu hsmall k hk H hH hLip hFin r d e hr he
  let Q : Measure (RingIncrements (k+1)) := quadraticRingGaussianIncrementLaw q W k
  let P : Measure (RingIncrements (k+1)) := pinnedRingGibbsProbabilityLaw k q W H hFin
  let A := incrementCube (k+1) r
  have hr₀ : 0 ≤ r := by unfold r gibbsIncrementRadius; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hQTail : Q.real Aᶜ ≤ e := by
    have hB := measureReal_quadraticRingGaussianIncrementLaw_cube_compl_le hq hδ hδ' hBulk hW hr₀ k
    have hExp := score_radius_gaussian_tail_exponent_le hδ hδ' hW hL hu
    have h := Real.exp_le_exp.mpr (neg_le_neg hExp)
    exact hB.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hPTail : P.real Aᶜ ≤ e :=
    measureReal_pinnedRingGibbsProbabilityLaw_cube_compl_le hq hδ hδ' hBulk hW hL hgap hu hsmall k hk hH hLip hFin
  let _ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hQMass : 1-e ≤ Q.real A := by
    rw [probReal_compl_eq_one_sub (measurableSet_incrementCube _ _)] at hQTail
    linarith only [hQTail]
  have hPos : 0 < Q.real A := (sub_pos.mpr he).trans_le hQMass
  have hP : P = Q.tilted (ringGibbsLogRatio q W H) :=
    toMeasure_pinnedRingGibbsProbabilityLaw_eq_tilt hq hδ hδ' hBulk hW hgap k hH hLip hFin
  have hI := (ringGibbsLogRatio_tilt_eq_density hq hδ hδ' hBulk hW hgap k hH hLip).1
  have hU (y : RingIncrements (k+1)) (hy : y ∈ A) : |ringGibbsLogRatio q W H y| ≤ d := by
    have h := hEnergy q W L r hq (by linarith) hW.le hL hr₀ hr H hLip y hy
    exact h.trans_eq (by unfold d; ring)
  have h := tvDist_tilted_le_of_abs_le_on Q hI (measurableSet_incrementCube _ _) hPos hd hU
  rw [← hP] at h
  have hDiv := div_le_div_of_nonneg_left (Real.exp_pos (2*d)).le (sub_pos.mpr he) hQMass
  exact h.trans (by linarith only [hDiv,hPTail,hQTail])

end NHBandPoisson
