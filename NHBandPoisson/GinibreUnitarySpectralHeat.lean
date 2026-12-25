module

public import NHBandPoisson.GinibreUnitaryHeatSummable
public import Mathlib.Topology.ContinuousMap.Compact

/-! The spectral series on the unitary group converges absolutely in the
uniform norm and satisfies the full Haar convolution semigroup law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace NHBandPoisson

variable {k : ℕ}
local notation "U" => ComplexUnitary (Fin k)
local notation "H" => complexUnitaryHaar (Fin k)
local notation "W" => GinibreWeylMode k

def ginibreWeylHeatCoefficient (t : ℝ) (a : W) : ℂ :=
  (ginibreWeylModeDimension a * Real.exp (-t*ginibreWeylModeEnergy a) : ℝ)

def ginibreWeylHeatTerm (t : ℝ) (a : W) : C(U, ℂ) :=
  ⟨fun u ↦ ginibreWeylHeatCoefficient t a * ginibreWeylModeCharacter a u,
    continuous_const.mul (continuous_ginibreWeylModeCharacter a)⟩

theorem norm_ginibreWeylHeatTerm_le (t : ℝ) (a : W) :
    ‖ginibreWeylHeatTerm t a‖ ≤ ginibreWeylModeDimension a^2 *
      Real.exp (-t*ginibreWeylModeEnergy a) := by
  have hD := (ginibreWeylModeDimension_pos a).le
  apply (ContinuousMap.norm_le (ginibreWeylHeatTerm t a) (by positivity)).mpr
  intro u
  change ‖ginibreWeylHeatCoefficient t a * ginibreWeylModeCharacter a u‖ ≤ _
  rw [norm_mul, ginibreWeylHeatCoefficient, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg hD (Real.exp_nonneg _))]
  calc
    _ ≤ (ginibreWeylModeDimension a * Real.exp (-t*ginibreWeylModeEnergy a)) *
        ginibreWeylModeDimension a := by
      exact mul_le_mul_of_nonneg_left (norm_ginibreWeylModeCharacter_le_dimension a u)
        (mul_nonneg hD (Real.exp_nonneg _))
    _ = _ := by ring

theorem summable_norm_ginibreWeylHeatTerm (t : ℝ) (ht : 0<t) :
    Summable fun a : W ↦ ‖ginibreWeylHeatTerm t a‖ :=
  (summable_ginibreWeylModeDimension_sq_mul_heat k t ht).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_ginibreWeylHeatTerm_le t)

def ginibreUnitarySpectralHeat (k : ℕ) (t : ℝ) : C(ComplexUnitary (Fin k), ℂ) :=
  ∑' a : GinibreWeylMode k, ginibreWeylHeatTerm t a

theorem ginibreUnitarySpectralHeat_apply (t : ℝ) (ht : 0<t) (u : U) :
    ginibreUnitarySpectralHeat k t u =
      ∑' a : W, ginibreWeylHeatCoefficient t a * ginibreWeylModeCharacter a u :=
  (ContinuousMap.evalCLM ℂ u).map_tsum (summable_norm_ginibreWeylHeatTerm t ht).of_norm

def ginibreUnitaryHaarIntegrate : C(U, ℂ) →L[ℂ] ℂ :=
  let L : C(U, ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := ∫ u : U, f u ∂H
      map_add' f g := integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' c f := integral_smul c (f : U → ℂ) }
  L.mkContinuous 1 fun f ↦ by
    change ‖∫ u : U, f u ∂H‖ ≤ _
    have h := norm_integral_le_of_norm_le_const (μ:=H)
      (ae_of_all _ fun u ↦ f.norm_coe_le_norm u)
    simpa only [probReal_univ, mul_one, one_mul] using h

private def ginibreContinuousLeftDifference (u : U) : C(U, U) :=
  ⟨fun v ↦ v⁻¹*u, continuous_inv.mul continuous_const⟩

private theorem integral_ginibreWeylHeatTerm_pair (s t : ℝ) (a b : W) (u : U) :
    (∫ v : U, ginibreWeylHeatTerm s a v * ginibreWeylHeatTerm t b (v⁻¹*u) ∂H) =
      if a=b then ginibreWeylHeatTerm (s+t) a u else 0 := by
  have h (v : U) :
      ginibreWeylHeatTerm s a v * ginibreWeylHeatTerm t b (v⁻¹*u) =
        (ginibreWeylHeatCoefficient s a * ginibreWeylHeatCoefficient t b) *
          (ginibreWeylModeCharacter a v * ginibreWeylModeCharacter b (v⁻¹*u)) := by
    change (ginibreWeylHeatCoefficient s a * ginibreWeylModeCharacter a v) *
      (ginibreWeylHeatCoefficient t b * ginibreWeylModeCharacter b (v⁻¹*u)) = _
    ring
  simp_rw [h, integral_const_mul, integral_ginibreWeylModeCharacter_convolution]
  split
  · rename_i he
    subst b
    rw [ginibreWeylModeCharacter_one]
    change _ = ginibreWeylHeatCoefficient (s+t) a * ginibreWeylModeCharacter a u
    simp only [ginibreWeylHeatCoefficient, Complex.ofReal_mul]
    rw [show -(s+t)*ginibreWeylModeEnergy a =
      -s*ginibreWeylModeEnergy a + -t*ginibreWeylModeEnergy a by ring, Real.exp_add, Complex.ofReal_mul]
    have hd : (ginibreWeylModeDimension a : ℂ) ≠ 0 := by
      exact_mod_cast (ginibreWeylModeDimension_pos a).ne'
    field_simp
  · rw [mul_zero]

private theorem norm_ginibreWeylHeatTerm_comp_le (t : ℝ) (a : W) (u : U) :
    ‖(ginibreWeylHeatTerm t a).comp (ginibreContinuousLeftDifference u)‖ ≤
      ‖ginibreWeylHeatTerm t a‖ := by
  refine (ContinuousMap.norm_le ((ginibreWeylHeatTerm t a).comp (ginibreContinuousLeftDifference u))
    (norm_nonneg _)).mpr fun x ↦ ?_
  exact (ginibreWeylHeatTerm t a).norm_coe_le_norm _

theorem integral_ginibreUnitarySpectralHeat_convolution
    (s t : ℝ) (hs : 0<s) (ht : 0<t) (u : U) :
    (∫ v : U, ginibreUnitarySpectralHeat k s v * ginibreUnitarySpectralHeat k t (v⁻¹*u) ∂H) =
      ginibreUnitarySpectralHeat k (s+t) u := by
  let L : C(U, ℂ) →L[ℂ] ℂ := ginibreUnitaryHaarIntegrate
  let Q : C(U, ℂ) →L[ℂ] C(U, ℂ) := ContinuousMap.compCLM ℂ ℂ (ginibreContinuousLeftDifference u)
  let A := ginibreWeylHeatTerm (k:=k) s
  let B (b : W) := Q (ginibreWeylHeatTerm t b)
  have hA : Summable fun a ↦ ‖A a‖ := summable_norm_ginibreWeylHeatTerm s hs
  have hB : Summable fun b ↦ ‖B b‖ :=
    (summable_norm_ginibreWeylHeatTerm t ht).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun b ↦ norm_ginibreWeylHeatTerm_comp_le t b u)
  have hP := summable_mul_of_summable_norm hA hB
  have hMapped := L.summable hP
  change L ((∑' a, A a) * Q (∑' b : W, ginibreWeylHeatTerm t b)) = _
  rw [Q.map_tsum (summable_norm_ginibreWeylHeatTerm t ht).of_norm]
  change L ((∑' a, A a)*(∑' b, B b)) = _
  rw [tsum_mul_tsum_of_summable_norm hA hB, L.map_tsum hP, hMapped.tsum_prod,
    ginibreUnitarySpectralHeat_apply _ (add_pos hs ht)]
  apply tsum_congr
  intro a
  change (∑' b : W, ∫ v : U, ginibreWeylHeatTerm s a v *
    ginibreWeylHeatTerm t b (v⁻¹*u) ∂H) = _
  simp_rw [integral_ginibreWeylHeatTerm_pair]
  rw [tsum_eq_single a]
  · rw [ite_eq_left rfl] <;> rfl
  · intro b hb
    exact ite_eq_right (Ne.symm hb)

end NHBandPoisson
