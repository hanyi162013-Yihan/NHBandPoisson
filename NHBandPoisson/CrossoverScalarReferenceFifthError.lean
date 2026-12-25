module

public import NHBandPoisson.CrossoverScalarFifthRemainderLimit
public import NHBandPoisson.CrossoverRankOneReferenceProfile
public import NHBandPoisson.CrossoverGaussianIndependentBlocks
public import NHBandPoisson.CrossoverScalarQuarticShift

/-! The fifth-order Taylor errors under the pinned Gaussian,
including the angular winding shift. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverScalarReferenceFifthError {l : ℕ} (R : ℝ → ℝ → ℝ) (q W d : ℝ)
    (x : Fin (l+1) → ℝ) : ℝ :=
  let z i := crossoverRankOneScalarReference q W x i+d
  W*(∑ i, crossoverRegularScalarRemainderWeight R (z ((finRotate (l+1)).symm i)) (z i))

theorem integrable_crossoverScalarReferenceFifthError {l : ℕ} (R : ℝ → ℝ → ℝ)
    (hR : Measurable (fun z : ℝ × ℝ ↦ R z.1 z.2))
    (h₀ : ∀ p x, 0≤R p x) {B : ℝ} (hB : 0≤B)
    (hBound : ∀ p x, |p|≤1/4 → |x|≤1/4 → R p x≤B) (q W d : ℝ) :
    Integrable (crossoverScalarReferenceFifthError (l:=l) R q W d)
      (crossoverGaussianBlockLaw (l+1)) := by
  let z (i : Fin (l+1)) (x : Fin (l+1) → ℝ) := crossoverRankOneScalarReference q W x i+d
  let e := (finRotate (l+1)).symm
  let F (i : Fin (l+1)) (x : Fin (l+1) → ℝ) :=
    crossoverRegularScalarRemainderWeight R (z (e i) x) (z i x)
  have hZ (i : Fin (l+1)) : Measurable (z i) :=
    (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference q W)).add_const d).measurable
  have hF (i : Fin (l+1)) : Measurable (F i) := by
    unfold F crossoverRegularScalarRemainderWeight
    apply Measurable.ite
    · exact (measurableSet_le (continuous_abs.measurable.comp (hZ (e i))) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp (hZ i)) measurable_const)
    · exact hR.comp ((hZ (e i)).prodMk (hZ i))
    · exact measurable_const
  have hI (i : Fin (l+1)) : Integrable (F i) (crossoverGaussianBlockLaw (l+1)) :=
    (integrable_const B).mono' (hF i).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      unfold F crossoverRegularScalarRemainderWeight
      split_ifs with hx
      · rw [Real.norm_of_nonneg (h₀ _ _)]
        exact hBound _ _ hx.1 hx.2
      · simpa only [norm_zero] using hB)
  exact ((integrable_finsetSum _ fun i _ ↦ hI i).const_mul W)

theorem crossoverScalarReferenceFifthError_nonneg {l : ℕ} (R : ℝ → ℝ → ℝ)
    (h₀ : ∀ p x, 0≤R p x) (q : ℝ) {W : ℝ} (hW : 0≤W) (d : ℝ) (x : Fin (l+1) → ℝ) :
    0≤crossoverScalarReferenceFifthError R q W d x := by
  unfold crossoverScalarReferenceFifthError crossoverRegularScalarRemainderWeight
  exact mul_nonneg hW (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp only [h₀,le_refl])

theorem tendsto_integral_crossoverScalarReferenceFifthError
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (l : ℕ → ℕ) (q W : ℕ → ℝ) (hW : Tendsto W atTop atTop)
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ)
    (R : ℕ → ℝ → ℝ → ℝ) (hR : ∀ n, Measurable (fun p : ℝ × ℝ ↦ R n p.1 p.2))
    (hR₀ : ∀ n p x, 0≤R n p x) {C : ℝ} (hC : 0≤C)
    (hLocal : ∀ᶠ n in atTop, ∀ p x r, 0≤r → r≤1/4 → |p|≤r → |x|≤r → R n p x≤C*r^5) :
    Tendsto (fun n ↦ ∫ x, crossoverScalarReferenceFifthError (R n) (q n) (W n)
      (crossoverRankOneWindingMean (l n+1) m) x ∂crossoverGaussianBlockLaw (l n+1)) atTop (𝓝 0) := by
  classical
  let L n := l n+1
  let t n := crossoverRankOneWindingMean (L n) m
  let A := τ+1
  let B := 24/δ^2
  let w n := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
  let R' n := if 0≤q n ∧ q n≤1-δ ∧ ∀ p x r, 0≤r → r≤1/4 → |p|≤r → |x|≤r → R n p x≤C*r^5
    then R n else fun _ _ ↦ 0
  have hA : 0≤A := by unfold A; positivity
  have hB : 0≤B := by unfold B; positivity
  have hAs : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n := by
    filter_upwards [hAspect.eventually_lt_const (lt_add_one τ),hW.eventually_gt_atTop 0] with n hn hw
    exact (div_le_iff₀ hw).mp hn.le
  have hWts : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤B := by
    filter_upwards [hBulk] with n hn
    have h := sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2
      (Nat.succ_pos (l n)) (Nat.zero_le (L n))
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) _).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by unfold B; ring))
  have hShift : ∀ᶠ n in atTop, |t n|≤1/Real.sqrt (W n) := by
    have h := (tendsto_crossoverScalarQuarticWindingShift hτ L W m hW hAspect).abs.eventually_lt_const
      (by norm_num : |(0:ℝ)|<1)
    filter_upwards [h,hW.eventually_gt_atTop 0] with n hn hw
    have hz : 0<Real.sqrt (W n) := Real.sqrt_pos.mpr hw
    apply (le_div_iff₀ hz).mpr
    change |Real.sqrt (W n)*t n|<1 at hn
    rw [abs_mul,abs_of_nonneg hz.le,mul_comm] at hn
    exact hn.le
  have hRM (n : ℕ) : Measurable (fun p : ℝ × ℝ ↦ R' n p.1 p.2) := by
    unfold R'
    split_ifs
    · exact hR n
    · exact measurable_const
  have hR'₀ (n : ℕ) (p x : ℝ) : 0≤R' n p x := by
    unfold R'
    split_ifs
    · exact hR₀ _ _ _
    · exact le_rfl
  have hR' (n : ℕ) (p x r : ℝ) (hr : 0≤r) (hr' : r≤1/4) (hp : |p|≤r) (hx : |x|≤r) :
      R' n p x≤C*r^5 := by
    unfold R'
    split_ifs with h
    · exact h.2.2 p x r hr hr' hp hx
    · positivity
  have h := tendsto_crossoverFilteredFifthRemainder L W t w hW hA hB zero_le_one hC
    hAs hWts hShift R' hRM hR'₀ hR'
  refine h.congr' ?_
  filter_upwards [hBulk,hLocal] with n hb hLoc
  have hId : R' n=R n := ite_eq_left ⟨hb.1,hb.2,hLoc⟩
  rw [hId]
  unfold crossoverScalarReferenceFifthError
  rw [integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change (∑ i, crossoverRegularScalarRemainderWeight (R n)
      ((Real.sqrt (W n))⁻¹*crossoverFilteredInnovation (finRotate (L n)).symm
        (Finset.range (L n)) (w n) x ((finRotate (L n)).symm i)+t n)
      ((Real.sqrt (W n))⁻¹*crossoverFilteredInnovation (finRotate (L n)).symm
        (Finset.range (L n)) (w n) x i+t n)) = _
    unfold crossoverRankOneScalarReference crossoverRankOneReferenceIncrement
    simp only [ite_true,div_eq_inv_mul,t,w,L]

end NHBandPoisson
