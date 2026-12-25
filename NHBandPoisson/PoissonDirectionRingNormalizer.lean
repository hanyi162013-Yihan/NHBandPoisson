module

public import NHBandPoisson.PoissonDirectionRingShare
public import NHBandPoisson.RevisedRingCube

/-! Lower bound the true normalizer by the tilted comparison normalizer.
Only a fixed small cube is needed for the local reverse inequality. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


private theorem compare_normalizers {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F G : X → ℝ≥0∞} (hF : Measurable F)
    {s : Set X} (hs : MeasurableSet s) {b : ℝ≥0∞}
    (hGF : ∀ x ∈ s, G x ≤ b * F x)
    (hfin : (∫⁻ x, G x ∂μ) ≠ ∞)
    (hout : (∫⁻ x in sᶜ, G x ∂μ) ≤ (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, G x ∂μ) :
    (∫⁻ x, G x ∂μ) ≤ 2 * (b * ∫⁻ x, F x ∂μ) := by
  let Z := ∫⁻ x, G x ∂μ
  let ZF := ∫⁻ x, F x ∂μ
  let half := (2 : ℝ≥0∞)⁻¹
  have h2 : 2 * half = 1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have hhalf : half + half = 1 := (two_mul half).symm.trans h2
  have hZ : (∫⁻ x in s, G x ∂μ) + ∫⁻ x in sᶜ, G x ∂μ = Z :=
    lintegral_add_compl G hs
  have hS : (∫⁻ x in s, G x ∂μ) ≤ b * ZF := by
    calc
      _ ≤ ∫⁻ x in s, b * F x ∂μ := setLIntegral_mono' hs hGF
      _ = b * ∫⁻ x in s, F x ∂μ := lintegral_const_mul _ hF
      _ ≤ b * ZF := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
  have hZ' : Z ≤ half * Z + b * ZF := by
    calc
      Z = (∫⁻ x in sᶜ, G x ∂μ) + ∫⁻ x in s, G x ∂μ := hZ.symm.trans (add_comm _ _)
      _ ≤ _ := add_le_add hout hS
  have hhalfZ : half * Z + half * Z = Z := by rw [← add_mul, hhalf, one_mul]
  have hhalfFin : half * Z ≠ ∞ := ENNReal.mul_ne_top (by simp [half]) hfin
  have hZle : half * Z ≤ b * ZF :=
    ENNReal.le_of_add_le_add_left hhalfFin (hhalfZ.le.trans hZ')
  rw [show (∫⁻ x, G x ∂μ) = 2 * (half * Z) by rw [← mul_assoc,h2,one_mul]]
  exact mul_le_mul' le_rfl hZle

theorem cube_normalizer {W k : ℕ} (hw : 4≤W) (hk : 4≤k+1)
    {q δ η L P : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hqδ : q≤1-δ)
    (hL : 0≤L) (hP : 0≤P) (hg : L<(W:ℝ)/2)
    (hR : gibbsIncrementRadius δ W L ((2*P+6)*Real.log ((W*(k+1):ℕ):ℝ))≤min η 1)
    {H : RingIncrements (k+1) → ℝ} {F : RingIncrements (k+1) → ℝ≥0∞}
    (hH : Measurable H) (hF : Measurable F)
    (hLip : ∀ y u, H y-H u≤L*∑ i, |y.val i-u.val i|)
    {b : ℝ≥0∞} (hGF : ∀ y∈incrementCube (k+1) η,
      gibbsWeight (fun _ ↦ q) W H y ≤ b*F y) :
    let μ := (pinnedIncrementMeasure k).withDensity (gibbsWeight (fun _ ↦ q) W H)
    IsFiniteMeasure μ ∧ μ univ ≤ 2*(b*∫⁻ y,F y ∂pinnedIncrementMeasure k) := by
  intro μ
  let N := ((W*(k+1):ℕ):ℝ)
  let D := 2*P+6
  let u := D*Real.log N
  let ν := pinnedIncrementMeasure k
  let R := gibbsIncrementRadius δ W L u
  let G := gibbsWeight (fun _ ↦ q) W H
  have hW : 0<(W:ℝ) := by exact_mod_cast (show 0<W by omega)
  have hk₀ : 0<k+1 := by omega
  have hu : 0 ≤ u := mul_nonneg (by unfold D; positivity)
    (Real.log_nonneg (by unfold N; exact_mod_cast (show 1≤W*(k+1) from Nat.one_le_iff_ne_zero.mpr (by positivity))))
  have hR₁ : R ≤ 1 := hR.trans (min_le_right _ _)
  have hRη : R ≤ η := hR.trans (min_le_left _ _)
  have hsmall' : 2 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 / 4 := by
    have h := (div_le_iff₀ hδ).1 hR₁
    change 1000 * (2 * L / W + Real.sqrt (28 * u / W)) ≤ 1 * δ at h
    linarith only [h, hδ₁]
  have hq₁ : q ≤ 1 := by linarith
  have hexit : (∫⁻ y in (incrementCube (k + 1) η)ᶜ, G y ∂ν) ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, G y ∂ν := by
    refine (lintegral_mono_set ?_).trans
      (gibbs_increment_maxTail_le hδ hq hqδ hW hL (by omega) ν hH hLip hu hsmall')
    intro y hy
    change ¬ ∀ i, |y.val i| ≤ η at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, hRη.trans_lt hi⟩
  have hN : 4 ≤ N := by
    unfold N
    exact_mod_cast hw.trans (Nat.le_mul_of_pos_right W hk₀)
  have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by
    unfold N
    exact_mod_cast Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < W)
  have hcoef : ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-u)) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_natCast (k + 1)]
    exact gibbsComparison_exit_factor_le_half hN (by positivity) hkN (by dsimp [D]; linarith)
  have hout : (∫⁻ y in (incrementCube (k + 1) η)ᶜ, G y ∂ν) ≤
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ y, G y ∂ν :=
    hexit.trans (mul_le_mul_of_nonneg_right hcoef zero_le)
  have hfin : (∫⁻ y, G y ∂ν) ≠ ∞ := gibbsWeight_lintegral_ne_top k hq hq₁ hW.le hg hH hLip
  have hμ : μ univ = ∫⁻ y,G y ∂ν := by
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ⟨⟨hμ.trans_lt (lt_top_iff_ne_top.mpr hfin)⟩, hμ.trans_le
    (compare_normalizers ν hF (measurableSet_incrementCube _ _) hGF hfin hout)⟩

end NHBandPoisson.DirectionRing

