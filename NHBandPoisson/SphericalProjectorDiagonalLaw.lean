module

public import NHBandPoisson.FixedWidthEigenlineProjectorMarginal
public import NHBandPoisson.SphericalShareParticipationConcentration
public import NHBandPoisson.PoissonRelativeRadialFamilyMarks

/-! The real spherical projector diagonal is a scaled coordinate share.
At widths at least two, its normalized exponential representation is atomless. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace NHBandPoisson

theorem map_sphericalProjectorLaw_diagonalReal {W : ℕ} (r : Fin W) :
    (sphericalProjectorLaw W).map (fun p ↦ (p (r, r)).re) =
      (sphericalCoordinateShareLaw W).map (fun u ↦ (W : ℝ) * u r) := by
  let μ := kernelSphereLaw (Fin W)
  let A := sphericalProjectorReadout (W := W)
  let B := squaredDirectionShares (I := Fin W)
  let F (p : Fin W × Fin W → ℂ) := (p (r, r)).re
  let G (v : Fin W → ℝ) := (W : ℝ) * v r
  have hA : Measurable A := continuous_sphericalProjectorReadout.measurable
  have hB : Measurable B := measurable_squaredDirectionShares
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_pi_apply (r, r))
  have hG : Measurable G := (measurable_pi_apply r).const_mul _
  have hEq : F ∘ A = G ∘ B := by
    funext v
    change ((W : ℂ) * (v r * conj (v r))).re = (W : ℝ) * ‖v r‖ ^ 2
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (μ.map A).map F = (μ.map B).map G
  rw [Measure.map_map hF hA, Measure.map_map hG hB, hEq]

theorem real_sphericalProjectorLaw_diagonalReal_tail {d : ℕ} (r : Fin (d + 1)) (t : ℝ) :
    (sphericalProjectorLaw (d + 1)).real {p | t < (p (r, r)).re} =
      if t < 0 then 1 else if t < ((d + 1 : ℕ) : ℝ) then (1 - t / ((d + 1 : ℕ) : ℝ)) ^ d else 0 := by
  let W := d + 1
  let μ := sphericalCoordinateShareLaw W
  let F (p : Fin W × Fin W → ℂ) := (p (r, r)).re
  let G (v : Fin W → ℝ) := (W : ℝ) * v r
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_pi_apply (r, r))
  have hG : Measurable G := (measurable_pi_apply r).const_mul _
  have hW : 0 < (W : ℝ) := by positivity
  have h : G ⁻¹' Ioi t = {v | t / (W : ℝ) < v r} := by
    ext v
    change t < (W : ℝ) * v r ↔ t / (W : ℝ) < v r
    rw [div_lt_iff₀ hW, mul_comm]
  have hMap : (sphericalProjectorLaw W).map F = μ.map G := map_sphericalProjectorLaw_diagonalReal r
  change (sphericalProjectorLaw W).real (F ⁻¹' Ioi t) = _
  rw [← map_measureReal_apply hF measurableSet_Ioi, hMap, map_measureReal_apply hG measurableSet_Ioi, h]
  by_cases ht : t < 0
  · rw [ite_eq_left ht]
    have hAE : {v | t / (W : ℝ) < v r} =ᵐ[μ] univ := by
      filter_upwards [ae_sphericalCoordinateShareLaw_mem_unitInterval r] with v hv
      change (t / (W : ℝ) < v r) = True
      exact eq_true ((div_neg_of_neg_of_pos ht hW).trans_le hv.1)
    rw [measureReal_congr hAE, probReal_univ]
  have ht₀ : 0 ≤ t / (W : ℝ) := div_nonneg (not_lt.mp ht) hW.le
  rw [ite_eq_right ht]
  by_cases htW : t < (W : ℝ)
  · have ht₁ : t / (W : ℝ) < 1 := (div_lt_iff₀ hW).mpr (by simpa using htW)
    change (μ {v | t / (W : ℝ) < v r}).toReal = _
    rw [sphericalCoordinateShareLaw_tail r ht₀ ht₁, ENNReal.toReal_ofReal (by positivity)]
    rw [ite_eq_left (show t < ((d + 1 : ℕ) : ℝ) from htW)]
  have ht₁ : 1 ≤ t / (W : ℝ) := (le_div_iff₀ hW).mpr (by simpa using not_lt.mp htW)
  change (μ {v | t / (W : ℝ) < v r}).toReal = _
  rw [sphericalCoordinateShareLaw_tail_zero_of_one_le r ht₁, ENNReal.toReal_zero]
  rw [ite_eq_right (show ¬ t < ((d + 1 : ℕ) : ℝ) from htW)]

set_option maxHeartbeats 6800000 in
theorem ae_sphericalCoordinateShareLaw_coordinate_ne {d : ℕ} (r : Fin (d + 2)) (t : ℝ) :
    ∀ᵐ p ∂sphericalCoordinateShareLaw (d + 2), p r ≠ t := by
  classical
  let W := d + 2
  let I := {j : Fin W // j ≠ r}
  let μ := expMeasure 1
  let ν := Measure.pi (fun _ : I ↦ μ)
  let E (z : Fin W → ℝ) := (z r, fun j : I ↦ z j.val)
  let S (y : I → ℝ) := ∑ i, y i
  let G (p : ℝ × (I → ℝ)) := p.1 / (p.1 + S p.2)
  have hE : Measurable E := (measurable_pi_apply r).prodMk
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
  have hS : Measurable S := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hG : Measurable G := measurable_fst.div (measurable_fst.add (hS.comp measurable_snd))
  have hSum : ∀ᵐ y ∂ν, 0 < S y := by
    obtain ⟨i, hi⟩ := exists_ne r
    let j : I := ⟨i, hi⟩
    have hOne : ∀ᵐ y ∂ν, ∀ i, 0 < y i :=
      ae_all_iff.mpr fun i ↦ (measurePreserving_eval (μ := fun _ : I ↦ μ) i).quasiMeasurePreserving.ae ae_unitExp_pos
    filter_upwards [hOne] with y hy
    exact (hy j).trans_le (Finset.single_le_sum (fun i _ ↦ (hy i).le) (Finset.mem_univ j))
  have hAtom : ∀ᵐ p ∂μ.prod ν, G p ≠ t := by
    have hB : MeasurableSet {p | G p ≠ t} := (hG (measurableSet_singleton t)).compl
    apply (Measure.ae_prod_iff_ae_ae hB).mpr
    apply (Measure.ae_ae_comm hB).mpr
    filter_upwards [hSum] with y hy
    let c := t * S y / (1 - t)
    have hVol : ∀ᵐ x : ℝ ∂volume, x ≠ c := by rw [ae_iff]; simp
    filter_upwards [ae_unitExp_pos, (withDensity_absolutelyContinuous _ _).ae_le hVol] with x hx hNo
    intro h
    have hD : 0 < x + S y := add_pos hx hy
    have hEq := (div_eq_iff hD.ne').mp (show x / (x + S y) = t from h)
    by_cases ht : t = 1
    · rw [ht, one_mul] at hEq
      linarith
    exact hNo ((eq_div_iff (sub_ne_zero.mpr (Ne.symm ht))).mpr (by nlinarith))
  have hMap : (unitExpSample W).map E = μ.prod ν := by
    unfold unitExpSample
    convert map_pi_eval_and_otherCoordinates μ r using 1
    apply congrArg (Measure.prod μ)
    unfold ν
    congr <;> exact Subsingleton.elim _ _
  have hEq (z : Fin W → ℝ) : normalizeCoordinateWeights z r = G (E z) := by
    unfold normalizeCoordinateWeights G E S
    rw [sum_split_pinned z r, add_comm _ (z r)]
  have hAE : ∀ᵐ p ∂(unitExpSample W).map E, G p ≠ t := hMap.symm ▸ hAtom
  rw [sphericalCoordinateShareLaw_eq_map_unitExpSample]
  have hSet : MeasurableSet {p : Fin W → ℝ | p r ≠ t} :=
    (measurableSet_eq_fun (measurable_pi_apply r) measurable_const).compl
  apply (ae_map_iff (measurable_normalizeCoordinateWeights W).aemeasurable hSet).mpr
  filter_upwards [ae_of_ae_map hE.aemeasurable hAE] with z hz
  change normalizeCoordinateWeights z r ≠ t
  rwa [hEq]

theorem ae_sphericalProjectorLaw_diagonalReal_ne {d : ℕ} (r : Fin (d + 2)) (t : ℝ) :
    ∀ᵐ p ∂sphericalProjectorLaw (d + 2), (p (r, r)).re ≠ t := by
  let W := d + 2
  let F (p : Fin W × Fin W → ℂ) := (p (r, r)).re
  let G (v : Fin W → ℝ) := (W : ℝ) * v r
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_pi_apply (r, r))
  have hG : Measurable G := (measurable_pi_apply r).const_mul _
  have h : ∀ᵐ p ∂(sphericalProjectorLaw W).map F, p ≠ t := by
    rw [map_sphericalProjectorLaw_diagonalReal r]
    apply (ae_map_iff hG.aemeasurable (measurableSet_singleton t).compl).mpr
    filter_upwards [ae_sphericalCoordinateShareLaw_coordinate_ne r (t / (W : ℝ))] with p hp
    intro he
    exact hp ((eq_div_iff (by positivity)).mpr (by simpa [G, mul_comm] using he))
  exact ae_of_ae_map hF.aemeasurable h

end NHBandPoisson
