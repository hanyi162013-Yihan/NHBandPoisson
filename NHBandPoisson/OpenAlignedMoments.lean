module

public import NHBandPoisson.OpenRightCofactorLower
public import NHBandPoisson.AlignedAmplitudeForm

/-! Exact row moments in amplitude coordinates for the ordinary open chain. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ComplexOrder ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def openSupportedMass (μ : Fin ℓ → ℝ) (k : Fin ℓ) (j : Fin ℓ) : ℝ :=
  if OpenAdjacent k j then μ j else 0

noncomputable def openAlignedMass (μ : Fin ℓ → ℝ) (k : Fin ℓ) : ℝ :=
  ∑ j, openSupportedMass μ k j

noncomputable def openAlignedShare (μ : Fin ℓ → ℝ) (k j : Fin ℓ) : ℝ :=
  openSupportedMass μ k j / openAlignedMass μ k

theorem openSupportedMass_nonneg (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 ≤ μ j) (k j : Fin ℓ) :
    0 ≤ openSupportedMass μ k j := by
  unfold openSupportedMass
  split <;> first | exact hμ j | exact le_rfl

theorem openAlignedMass_pos (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (k : Fin ℓ) :
    0 < openAlignedMass μ k := by
  have h : openSupportedMass μ k k ≤ openAlignedMass μ k :=
    Finset.single_le_sum (fun j _ ↦ openSupportedMass_nonneg μ (fun j ↦ (hμ j).le) k j) (Finset.mem_univ k)
  exact (hμ k).trans_le (by simpa [openSupportedMass, OpenAdjacent] using h)

theorem openAlignedShare_nonneg (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (k j : Fin ℓ) :
    0 ≤ openAlignedShare μ k j :=
  div_nonneg (openSupportedMass_nonneg μ (fun j ↦ (hμ j).le) k j) (openAlignedMass_pos μ hμ k).le

theorem sum_openAlignedShare (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (k : Fin ℓ) :
    ∑ j, openAlignedShare μ k j = 1 := by
  simp only [openAlignedShare, ← Finset.sum_div]
  exact div_self (openAlignedMass_pos μ hμ k).ne'

theorem openAlignedShare_self (μ : Fin ℓ → ℝ) (k : Fin ℓ) :
    openAlignedShare μ k k = μ k / openAlignedMass μ k := by
  simp [openAlignedShare, openSupportedMass, OpenAdjacent]

theorem openActive_alignedVector_normSq (a : Fin W) (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 ≤ μ j) (r : Site W ℓ) :
    (∑ c : OpenKernelActive r, ‖alignedVector a μ c.val‖^2) = openAlignedMass μ r.1 := by
  let f (p : OpenNeighborBlock r.1 × Fin W) := ‖alignedVector a μ (p.1.val,p.2)‖^2
  calc
    _ = ∑ p, f p := (openKernelActiveBlockEquiv r).sum_comp f
    _ = ∑ j : OpenNeighborBlock r.1, μ j.val := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ ↦ blockMass_alignedVector a μ j.val (hμ j.val)
    _ = _ := by
      unfold openAlignedMass openSupportedMass
      rw [← Finset.sum_filter]
      simpa only [Finset.subtype_univ] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := OpenAdjacent r.1) μ)

/-- The spectral column changes sign to match the shared amplitude moment convention. -/
noncomputable def openAmplitudeColumnFactors (b : Fin ℓ) (a : Fin W) (μ : Fin ℓ → ℝ) (c : Site W ℓ) : ℂ :=
  if c = (b,a) then -alignedColumnFactors a μ c else alignedColumnFactors a μ c

noncomputable def openScaledAlignedMoments (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ) :
    Site W ℓ → BandMatrix W ℓ :=
  scaleMomentColumns (openAmplitudeColumnFactors b a μ) (openRightAffineRowMoment (alignedVector a μ) z (b,a))

theorem determinantMoment_openScaledAlignedMoments (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    determinantMoment (openScaledAlignedMoments b a z μ) =
      ((∏ j, μ j : ℝ) : ℂ) * determinantMoment (openRightAffineRowMoment (alignedVector a μ) z (b,a)) := by
  have h : ‖∏ c, openAmplitudeColumnFactors b a μ c‖^2 = ∏ j, μ j := by
    rw [← norm_prod_alignedColumnFactors_sq a μ hμ, norm_prod, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun c _ ↦ by unfold openAmplitudeColumnFactors; split <;> simp
  rw [openScaledAlignedMoments, determinantMoment_scaleColumns, h]

noncomputable def openCenteredAlignedMoment (b : Fin ℓ) (a : Fin W) (μ : Fin ℓ → ℝ)
    (r : Site W ℓ) : BandMatrix W ℓ :=
  let C : Matrix (Site W ℓ) (OpenKernelActive r) ℂ := Matrix.of fun c j ↦
    openAmplitudeColumnFactors b a μ c * openRightAffineRowLinear (alignedVector a μ) (b,a) r c j
  entryVariance W • (C * Cᴴ)

noncomputable def openScaledAlignedMean (b : Fin ℓ) (a : Fin W) (z : ℂ) (μ : Fin ℓ → ℝ)
    (r c : Site W ℓ) : ℂ :=
  openAmplitudeColumnFactors b a μ c * openRightAffineRowOffset (alignedVector a μ) z (b,a) r c

theorem openScaledAlignedMoments_eq_centered_add_mean (b : Fin ℓ) (a : Fin W) (z : ℂ)
    (μ : Fin ℓ → ℝ) (r : Site W ℓ) :
    openScaledAlignedMoments b a z μ r = openCenteredAlignedMoment b a μ r +
      Matrix.vecMulVec (openScaledAlignedMean b a z μ r) (star (openScaledAlignedMean b a z μ r)) := by
  ext c d
  simp only [openScaledAlignedMoments,scaleMomentColumns,Matrix.of_apply,openRightAffineRowMoment,
    openCenteredAlignedMoment,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,openScaledAlignedMean,Complex.real_smul,
    Pi.star_apply,Complex.star_def,map_mul]
  simp_rw [show ∀ j : OpenKernelActive r,
    (openAmplitudeColumnFactors b a μ c * openRightAffineRowLinear (alignedVector a μ) (b,a) r c j) *
      (conj (openAmplitudeColumnFactors b a μ d) * conj (openRightAffineRowLinear (alignedVector a μ) (b,a) r d j)) =
    (openAmplitudeColumnFactors b a μ c * conj (openAmplitudeColumnFactors b a μ d)) *
      (openRightAffineRowLinear (alignedVector a μ) (b,a) r c j *
        conj (openRightAffineRowLinear (alignedVector a μ) (b,a) r d j)) by intro j; ring,
    ← Finset.mul_sum]
  ring

theorem openCenteredAlignedMoment_projection (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (r c d : Site W ℓ) :
    openCenteredAlignedMoment b a μ r c d =
      alignedColumnFactors a μ c * conj (alignedColumnFactors a μ d) *
        (if c ≠ (b,a) ∧ d ≠ (b,a) ∧ OpenAdjacent r.1 c.1 ∧ OpenAdjacent r.1 d.1 then
          (entryVariance W : ℂ) * ((if c=d then 1 else 0) -
            conj (alignedVector a μ c) * alignedVector a μ d / (openAlignedMass μ r.1 : ℂ))
        else 0) := by
  let v := alignedVector a μ
  let A := openRightAffineRowLinear v (b,a) r
  let f := openAmplitudeColumnFactors b a μ
  change (entryVariance W : ℂ) * ∑ j, (f c * A c j) * conj (f d * A d j) = _
  by_cases hc0 : c = (b,a)
  · simp [A,openRightAffineRowLinear,hc0]
  by_cases hd0 : d = (b,a)
  · simp [A,openRightAffineRowLinear,hd0]
  by_cases hc : OpenAdjacent r.1 c.1
  · by_cases hd : OpenAdjacent r.1 d.1
    · let u (j : OpenKernelActive r) := v j.val
      have hM : ∑ j : OpenKernelActive r, ‖u j‖^2 = openAlignedMass μ r.1 :=
        openActive_alignedVector_normSq a μ (fun j ↦ (hμ j).le) r
      have h := sum_gaussianResidualCoefficients_mul_conj u
        (hM ▸ openAlignedMass_pos μ hμ r.1) (⟨c,hc⟩ : OpenKernelActive r) ⟨d,hd⟩
      have he : (⟨c,hc⟩ : OpenKernelActive r) = ⟨d,hd⟩ ↔ c=d :=
        ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
      simp only [hM,he,u] at h
      simp only [A,openRightAffineRowLinear,Matrix.of_apply,
        f,openAmplitudeColumnFactors,ne_eq,hc0,hd0,hc,hd,dite_true,and_true,ite_true,ite_false,not_false_eq_true,map_mul]
      simp_rw [show ∀ x y w t : ℂ, x*y*(w*t)=(x*w)*(y*t) by intros; ring]
      rw [← Finset.mul_sum,h]
      ring
    · simp [A,openRightAffineRowLinear,hd0,hd]
  · simp [A,openRightAffineRowLinear,hc0,hc]

theorem openCenteredAlignedMoment_eq_of_block_eq (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) {r s : Site W ℓ} (hrs : r.1=s.1) :
    openCenteredAlignedMoment b a μ r=openCenteredAlignedMoment b a μ s := by
  ext c d
  rw [openCenteredAlignedMoment_projection b a μ hμ,openCenteredAlignedMoment_projection b a μ hμ,hrs]

theorem openCenteredAlignedMoment_transverse (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (r c d : Site W ℓ) (hc : c.2≠a) (hd : d.2≠a) :
    openCenteredAlignedMoment b a μ r c d =
      if c=d ∧ OpenAdjacent r.1 c.1 then (entryVariance W : ℂ) else 0 := by
  have hci : c≠(b,a) := fun h ↦ hc (congrArg Prod.snd h)
  have hdi : d≠(b,a) := fun h ↦ hd (congrArg Prod.snd h)
  rw [openCenteredAlignedMoment_projection b a μ hμ]
  by_cases he : c=d
  · subst d
    simp [hci,hc,alignedColumnFactors,alignedVector]
  · simp [hci,hdi,hc,hd,he,alignedColumnFactors,alignedVector]

theorem openCenteredAlignedMoment_mixed (b : Fin ℓ) (a : Fin W)
    (μ : Fin ℓ → ℝ) (hμ : ∀ j, 0 < μ j) (r c d : Site W ℓ) (h : c.2=a ∧ d.2≠a ∨ c.2≠a ∧ d.2=a) :
    openCenteredAlignedMoment b a μ r c d = 0 := by
  rw [openCenteredAlignedMoment_projection b a μ hμ]
  rcases h with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · have he : c≠d := fun h ↦ hd (h ▸ hc)
    simp [he,alignedVector,hd]
  · have he : c≠d := fun h ↦ hc (h ▸ hd)
    simp [he,alignedVector,hc]

end NHBandPoisson
