module

public import NHBandPoisson.CrossoverCountVectorMomentTransport
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Corollary 16.2. Couplings of count vectors in the ℓ¹ metric from
atom convergence and convergence of first moments. Both laws may move.
The proof matches common mass on a finite diagonal and charges only the
remaining first moments, avoiding any second moment at infinite time. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ

def crossoverCountMass (v : V) := ENNReal.ofReal (crossoverCountVectorSize v)

def crossoverCountFirstMoment (μ : Measure V) := ∫⁻ v,crossoverCountMass v ∂μ

def crossoverMatchedMass (μ ν : Measure V) (A : Finset V) :=
  ∑ v∈A,crossoverCountMass v*min (μ {v}) (ν {v})

theorem exists_crossoverCountCoupling_firstMoment_bound (μ ν : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Finset V) :
    ∃ Γ : Measure (V×V),Γ.map Prod.fst=μ ∧ Γ.map Prod.snd=ν ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ) +
        (crossoverMatchedMass μ ν A+crossoverMatchedMass μ ν A)
        ≤ crossoverCountFirstMoment μ+crossoverCountFirstMoment ν := by
  classical
  let C := crossoverCountDiagonalSubcoupling A μ ν
  obtain ⟨hC₁,hC₂,_,_⟩ := crossoverCountDiagonalSubcoupling_spec A μ ν
  obtain ⟨Γ,hΓ₁,hΓ₂,hC,_⟩ := exists_measureCoupling_extending_submeasure μ ν C hC₁ hC₂
  let D (p : V×V) := if p.1=p.2 then crossoverCountMass p.1 else 0
  have hd : Measurable D := Measurable.of_discrete
  have hMatch : crossoverMatchedMass μ ν A=∫⁻ p,D p ∂C := by
    unfold C crossoverCountDiagonalSubcoupling crossoverMatchedMass
    rw [lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl
    intro v _
    rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
    simp only [D,ite_true,mul_comm]
  have hDom : crossoverMatchedMass μ ν A≤∫⁻ p,D p ∂Γ :=
    hMatch.trans_le (lintegral_mono' hC le_rfl)
  have hp (p : V×V) : crossoverCountTransportCost p+(D p+D p)≤
      crossoverCountMass p.1+crossoverCountMass p.2 := by
    by_cases he : p.1=p.2
    · simp [D,crossoverCountTransportCost,crossoverCountVectorCost,he]
    simp only [D,ite_eq_right he,add_zero]
    unfold crossoverCountTransportCost crossoverCountMass
    rw [← ENNReal.ofReal_add (crossoverCountVectorSize_nonneg _) (crossoverCountVectorSize_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (crossoverCountVectorCost_le_size_add _ _)
  have hm : Measurable (crossoverCountMass (I:=I)) := Measurable.of_discrete
  have hfst : Measurable (fun p : V×V ↦ crossoverCountMass p.1) := hm.comp measurable_fst
  have hi := lintegral_mono (μ:=Γ) hp
  rw [lintegral_add_left measurable_crossoverCountTransportCost,lintegral_add_left hd,
    lintegral_add_left hfst,← lintegral_map hm measurable_fst,
    ← lintegral_map hm measurable_snd,hΓ₁,hΓ₂] at hi
  exact ⟨Γ,hΓ₁,hΓ₂,(add_le_add le_rfl (add_le_add hDom hDom)).trans hi⟩

/-- A coupling formulation of convergence in W₁. The finite family of
coordinates may overlap, and the limiting count law need not be Poisson. -/
theorem eventually_exists_crossoverCountCoupling_of_firstMoments
    (μ ν : ℕ→Measure V) [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    (P : Measure V) (hP : crossoverCountFirstMoment P≠∞)
    (hμ : ∀ v,Tendsto (fun n ↦ μ n {v}) atTop (𝓝 (P {v})))
    (hν : ∀ v,Tendsto (fun n ↦ ν n {v}) atTop (𝓝 (P {v})))
    (hμ₁ : Tendsto (fun n ↦ crossoverCountFirstMoment (μ n)) atTop (𝓝 (crossoverCountFirstMoment P)))
    (hν₁ : Tendsto (fun n ↦ crossoverCountFirstMoment (ν n)) atTop (𝓝 (crossoverCountFirstMoment P)))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∃ Γ : Measure (V×V),Γ.map Prod.fst=μ n ∧ Γ.map Prod.snd=ν n ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)<ENNReal.ofReal ε := by
  classical
  let M := crossoverCountFirstMoment P
  let F (A : Finset V) := ∑ v∈A,crossoverCountMass v*P {v}
  have hF : Tendsto F atTop (𝓝 M) := by
    unfold M crossoverCountFirstMoment
    rw [lintegral_countable']
    exact ENNReal.summable.hasSum
  have hlt : M+M<ENNReal.ofReal ε+(M+M) := by
    rw [add_comm (ENNReal.ofReal ε)]
    exact ENNReal.lt_add_right (ENNReal.add_ne_top.mpr ⟨hP,hP⟩) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨A,hA⟩ := (((hF.add hF).const_add (ENNReal.ofReal ε)).eventually_const_lt hlt).exists
  have hMatch : Tendsto (fun n ↦ crossoverMatchedMass (μ n) (ν n) A) atTop (𝓝 (F A)) := by
    unfold crossoverMatchedMass F
    apply tendsto_finsetSum
    intro v _
    have ht := (hμ v).min (hν v)
    rw [min_self] at ht
    exact ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [(hμ₁.add hν₁).eventually_lt ((hMatch.add hMatch).const_add (ENNReal.ofReal ε)) hA]
    with n hn
  obtain ⟨Γ,h₁,h₂,hCost⟩ := exists_crossoverCountCoupling_firstMoment_bound (μ n) (ν n) A
  exact ⟨Γ,h₁,h₂,lt_of_add_lt_add_right (hCost.trans_lt hn)⟩

end NHBandPoisson
