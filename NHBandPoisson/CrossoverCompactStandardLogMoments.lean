module

public import NHBandPoisson.CrossoverCompactHeatLogStandardLaw
public import NHBandPoisson.GinibreCyclicHaarJacobian
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Standardized compact logarithms have bounded moments in their
Frobenius coordinate law, as do the limiting independent Gaussians. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin k×Fin k→ℝ)

theorem norm_crossoverCompactStandardizedLog_le {t : ℝ} (ht : 0<t) (ζ : G→M) (u : G) :
    ‖crossoverCompactStandardizedLog ζ t u‖≤(2/Real.sqrt t)*‖ζ u‖ := by
  let rd := ginibreHermitianCoordinateReadout k
  have ht' : 0<Real.sqrt t := Real.sqrt_pos.2 ht
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg (by norm_num) ht'.le) (norm_nonneg _))).mpr ?_
  intro p
  have hW : 1/2≤crossoverCompactFrobeniusWeight p := by
    unfold crossoverCompactFrobeniusWeight
    split_ifs
    · norm_num
    · have h₂ : Real.sqrt 2≤2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have h := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) h₂
      simpa only [one_div] using h
  have hW' : 0<crossoverCompactFrobeniusWeight p := (by norm_num : (0:ℝ)<1/2).trans_le hW
  have hCoord : |rd (ζ u) p|≤‖ζ u‖ := by
    have hi := (norm_le_pi_norm (rd (ζ u)) p).trans (norm_ginibreHermitianCoordinateReadout_le_operator (ζ u))
    exact (show ‖rd (ζ u) p‖=|rd (ζ u) p| from Real.norm_eq_abs _) ▸ hi
  rw [Real.norm_eq_abs,crossoverCompactStandardizedLog,abs_div,
    abs_of_pos (mul_pos hW' ht')]
  apply (div_le_iff₀ (mul_pos hW' ht')).mpr
  refine hCoord.trans ?_
  have h := mul_le_mul_of_nonneg_right hW (norm_nonneg (ζ u))
  calc
    _ ≤ 2*(crossoverCompactFrobeniusWeight p*‖ζ u‖) := by linarith only [h]
    _ = _ := by field_simp [ht'.ne']

theorem memLp_and_eLpNorm_id_crossoverCompactStandardizedLog_map_le
    (η : Measure G) (ζ : G→M) (hζ : Measurable ζ) {t C : ℝ} (ht : 0<t)
    {p : ℝ≥0∞} (hLp : MemLp ζ p η) (hBound : eLpNorm ζ p η≤ENNReal.ofReal (C*Real.sqrt t)) :
    let P := η.map (crossoverCompactStandardizedLog ζ t)
    MemLp (id:V→V) p P ∧ eLpNorm (id:V→V) p P≤ENNReal.ofReal (2*C) := by
  intro P
  let R := crossoverCompactStandardizedLog ζ t
  have hR : Measurable R := measurable_crossoverCompactStandardizedLog ζ hζ t
  have hid : AEStronglyMeasurable (id:V→V) P := continuous_id.aestronglyMeasurable
  let b := 2/Real.sqrt t
  have hb : 0≤b := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  let F (u : G) := b • ζ u
  have hDom (u : G) : ‖R u‖≤‖F u‖ := by
    dsimp only [F]
    rw [norm_smul,Real.norm_of_nonneg hb]
    exact norm_crossoverCompactStandardizedLog_le ht ζ u
  have hF : MemLp F p η := hLp.const_smul b
  have hR' : MemLp R p η := hF.mono hR.aestronglyMeasurable (ae_of_all _ hDom)
  refine ⟨(memLp_map_measure_iff hid hR.aemeasurable).mpr hR',?_⟩
  rw [eLpNorm_map_measure hid hR.aemeasurable]
  change eLpNorm R p η≤_
  calc
    _ ≤ eLpNorm F p η := eLpNorm_mono_ae hR.aestronglyMeasurable (ae_of_all _ hDom)
    _ ≤ ENNReal.ofReal b*ENNReal.ofReal (C*Real.sqrt t) := by
      have hEq : eLpNorm F p η=‖b‖ₑ*eLpNorm ζ p η := eLpNorm_const_smul b ζ p η
      rw [hEq,← ofReal_norm,Real.norm_of_nonneg hb]
      exact mul_le_mul' le_rfl hBound
    _ = _ := by
      rw [← ENNReal.ofReal_mul hb]
      congr 1
      dsimp only [b]
      field_simp [(Real.sqrt_pos.2 ht).ne']

theorem memLp_id_gaussianPi {I : Type*} [Fintype I] {p : ℝ≥0∞} (hp : p≠⊤) :
    MemLp (id : (I→ℝ)→I→ℝ) p (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) := by
  apply memLp_pi_iff.mpr
  intro i
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving (measurePreserving_eval _ i)

end NHBandPoisson
