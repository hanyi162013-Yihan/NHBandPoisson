module

public import NHBandPoisson.GinibreSpectralBridgeDyadicMoments
public import NHBandPoisson.GinibreSpectralBridgeTotalEnergy

/-! Fixed moments of the total energy follow from its normalized
exponential moment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

def ginibreTotalStepEnergy {k L : ℕ} (x : Fin L → G[k]) : ℝ :=
  ∑ i, ginibreAngularStepEnergy (x i)

theorem ginibreTotalStepEnergy_nonneg {k L : ℕ} (x : Fin L → G[k]) :
    0≤ginibreTotalStepEnergy x := Finset.sum_nonneg fun i _ ↦ ginibreAngularStepEnergy_nonneg (x i)

theorem measurable_ginibreTotalStepEnergy (k L : ℕ) :
    Measurable (ginibreTotalStepEnergy (k:=k) (L:=L)) :=
  Finset.measurable_sum _ (fun i _ ↦ measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i))

set_option maxHeartbeats 3600000 in
theorem exists_eLpNorm_ginibreSpectralHeatBridge_total_length_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, 0<j → ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l : ℕ,
      1≤l → (l+1:ℝ)*τ≤T →
      eLpNorm (fun x : Fin (l+1) → G[k] ↦ Real.sqrt (ginibreTotalStepEnergy x))
        ((2*j:ℕ):ℝ≥0∞) (ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*Real.sqrt ((l+1:ℝ)*τ)) := by
  obtain ⟨T,a,B,hT,ha,hB,hEx⟩ := exists_ginibreSpectralHeatBridge_total_energy_exponential_le k hk
  refine ⟨T,hT,fun j hj ↦ ?_⟩
  let C := (j.factorial:ℝ)*((1/a)^j)*B
  have hC : 0<C := by
    unfold C
    have : 0<(j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
    positivity
  let p := 2*j
  have hp : 0<p := by unfold p; omega
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  refine ⟨C^(1/(p:ℝ)),by positivity,?_⟩
  intro τ hτ l hl hSmall
  let t := (l+1:ℝ)*τ
  let ν := ginibreSpectralHeatBridge k τ l
  let E := ginibreTotalStepEnergy (k:=k) (L:=l+1)
  let f := fun x ↦ Real.sqrt (E x)
  let K := (j.factorial:ℝ)*(t/a)^j
  have hK : 0≤K := by unfold K t; positivity
  have ht : 0<t := by unfold t; positivity
  have hF : (∫⁻ x, ENNReal.ofReal ((f x)^p) ∂ν)≤ENNReal.ofReal (C*t^j) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K*ENNReal.ofReal (Real.exp (a*E x/t)) ∂ν := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ((Real.sqrt (E x))^(2*j))≤
          ENNReal.ofReal K*ENNReal.ofReal (Real.exp (a*E x/t))
        rw [pow_mul,Real.sq_sqrt (ginibreTotalStepEnergy_nonneg x),← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (ginibre_energy_pow_le_exp ht ha (ginibreTotalStepEnergy_nonneg x) j)
      _ ≤ ENNReal.ofReal K*ENNReal.ofReal B := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (hEx τ hτ l hl hSmall)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hK]
        congr 1
        unfold C K
        simp only [div_pow,one_pow,div_eq_mul_inv]
        ring
  refine (ginibre_eLpNorm_le_of_integral_power ν f
    (Real.continuous_sqrt.measurable.comp (measurable_ginibreTotalStepEnergy _ _))
    (fun _ ↦ Real.sqrt_nonneg _) hp (by positivity) hF).trans_eq ?_
  rw [Real.mul_rpow hC.le (by positivity),← Real.rpow_natCast_mul ht.le]
  have hRange : (j:ℝ)*(1/(p:ℝ))=1/2 := by
    unfold p
    push_cast
    have h : (j:ℝ)≠0 := by exact_mod_cast hj.ne'
    field_simp
  rw [hRange,← Real.sqrt_eq_rpow]

end NHBandPoisson
