module

public import NHBandPoisson.CrossoverRankOneSignedRadialDensity
public import NHBandPoisson.CrossoverPinnedPhysicalDefect
public import NHBandPoisson.CrossoverRankOnePhysicalRegularWinding

/-! The full and regular rank-one signed tests on the pinned
positive and principal angular increment coordinates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ × ℝ
local notation "P" => C(unitInterval,ℝ)

def crossoverPinnedRankOnePositive (m : ℤ) (z : V) : J → ℝ :=
  Prod.fst ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) z

def crossoverPinnedRankOneAngle (m : ℤ) (z : V) : J → ℝ :=
  Prod.snd ∘ crossoverPinnedScalarPair (2*Real.pi*(m:ℝ)) z

theorem continuous_crossoverPinnedScalarPair (s : ℝ) :
    Continuous (crossoverPinnedScalarPair (n:=l) s) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [crossoverPinnedScalarPair,Fin.lastCases_last,crossoverPinnedLastPair]
    fun_prop
  · simpa only [crossoverPinnedScalarPair,Fin.lastCases_castSucc] using
      (continuous_apply i : Continuous (fun z : V ↦ z i))

theorem continuous_crossoverPinnedRankOnePositive (m : ℤ) :
    Continuous (crossoverPinnedRankOnePositive (l:=l) m) :=
  continuous_pi fun i ↦ continuous_fst.comp
    ((continuous_apply i).comp (continuous_crossoverPinnedScalarPair _))

theorem continuous_crossoverPinnedRankOneAngle (m : ℤ) :
    Continuous (crossoverPinnedRankOneAngle (l:=l) m) :=
  continuous_pi fun i ↦ continuous_snd.comp
    ((continuous_apply i).comp (continuous_crossoverPinnedScalarPair _))

def crossoverPinnedRankOnePrincipalChart (m : ℤ) : Set V :=
  {z | ∀ i, |crossoverPinnedRankOneAngle m z i|≤Real.pi}

def crossoverPinnedRankOneRegularChart (m : ℤ) (ρ : ℝ) : Set V :=
  {z | ∀ i, |crossoverPinnedRankOnePositive m z i|+|crossoverPinnedRankOneAngle m z i|≤ρ}

theorem measurableSet_crossoverPinnedRankOnePrincipalChart (m : ℤ) :
    MeasurableSet (crossoverPinnedRankOnePrincipalChart (l:=l) m) := by
  rw [crossoverPinnedRankOnePrincipalChart,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i : J ↦ measurableSet_le
    (((continuous_apply i).comp (continuous_crossoverPinnedRankOneAngle m)).abs.measurable)
    measurable_const)

theorem measurableSet_crossoverPinnedRankOneRegularChart (m : ℤ) (ρ : ℝ) :
    MeasurableSet (crossoverPinnedRankOneRegularChart (l:=l) m ρ) := by
  rw [crossoverPinnedRankOneRegularChart,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i : J ↦ measurableSet_le
    ((((continuous_apply i).comp (continuous_crossoverPinnedRankOnePositive m)).abs.add
      ((continuous_apply i).comp (continuous_crossoverPinnedRankOneAngle m)).abs).measurable)
    measurable_const)

theorem crossoverPinnedRankOneRegularChart_subset_principal {ρ : ℝ} (hρ : ρ≤Real.pi) (m : ℤ) :
    crossoverPinnedRankOneRegularChart (l:=l) m ρ ⊆ crossoverPinnedRankOnePrincipalChart m :=
  fun _ hz i ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans ((hz i).trans hρ)

def crossoverPinnedRankOneProfile (m : ℤ) (z : V) : P :=
  unitIntervalNormalizedExponentialPath 1 (ringIncrementPathReadout (l+1) 1
    ⟨crossoverPinnedRankOnePositive m z,sum_crossoverPinnedScalarPair_fst _ z⟩)

theorem continuous_crossoverPinnedRankOneProfile (m : ℤ) :
    Continuous (crossoverPinnedRankOneProfile (l:=l) m) :=
  (continuous_unitIntervalNormalizedExponentialPath 1).comp
    ((continuous_ringIncrementPathReadout _ _).comp
      ((continuous_crossoverPinnedRankOnePositive m).subtype_mk
        (sum_crossoverPinnedScalarPair_fst _)))

def crossoverPinnedRankOneSignedTest (m : ℤ) (k : ℕ) (a : ℂ) (g : P → ℂ) (z : V) : ℂ :=
  let b := crossoverPinnedRankOnePositive m z
  let y := crossoverPinnedRankOneAngle m z
  (Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b):ℂ)*
    crossoverRankOneSignedRadialIntegral k a b y * g (crossoverPinnedRankOneProfile m z)

theorem measurable_crossoverPinnedRankOneSignedTest (hL : 3≤l+1) (m : ℤ) (k : ℕ) (a : ℂ)
    {g : P → ℂ} (hg : Measurable g) :
    Measurable (crossoverPinnedRankOneSignedTest (l:=l) m k a g) := by
  have hb := (continuous_crossoverPinnedRankOnePositive (l:=l) m).measurable
  have hy := (continuous_crossoverPinnedRankOneAngle (l:=l) m).measurable
  have hE := (continuous_periodicEnergy (‖a‖^2) (l+1)).measurable.comp hb
  have hF := Complex.continuous_ofReal.measurable.comp (hE.const_mul (-(k+1:ℝ))).exp
  exact (hF.mul (measurable_crossoverRankOneSignedRadialIntegral hL hb hy k a)).mul
    (hg.comp (continuous_crossoverPinnedRankOneProfile m).measurable)

theorem ofReal_norm_crossoverPinnedRankOneSignedTest_le_defectDensity (m : ℤ) (k : ℕ) (a : ℂ)
    (g : P → ℂ) {M ε : ℝ} (hg : ∀ p, ‖g p‖≤M) (D : Finset J)
    {z : V} (hz : z∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε D) :
    ENNReal.ofReal ‖crossoverPinnedRankOneSignedTest m k a g z‖ ≤
      ENNReal.ofReal M*crossoverPinnedPhysicalRankOneDefectDensity m ε D k a z := by
  let b := crossoverPinnedRankOnePositive m z
  let y := crossoverPinnedRankOneAngle m z
  let Q₀ := (crossoverPinnedPhysicalRadialChart m z).siteComplement
  have hy : (∑ i, y i)=2*Real.pi*(m:ℝ) := sum_crossoverPinnedScalarPair_snd _ _
  have hQ₀ := (crossoverPinnedPhysicalRadialChart m z).siteCompletion
  let E := Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b)
  unfold crossoverPinnedRankOneSignedTest crossoverPinnedPhysicalRankOneDefectDensity
  rw [indicator_of_mem hz]
  change ENNReal.ofReal ‖(E:ℂ)*crossoverRankOneSignedRadialIntegral k a b y*
    g (crossoverPinnedRankOneProfile m z)‖ ≤ ENNReal.ofReal M*
    (ENNReal.ofReal (Real.exp (-(k+1:ℝ)*∑ i, crossoverScalarFrameStepEnergy (‖a‖^2) (b ((finRotate (l+1)).symm i)) (b i))) *
      crossoverRankOnePhysicalMixedRadialAbsolute (insert (Fin.last l) D) k a b y Q₀)
  rw [sum_crossoverScalarFrameStepEnergy,crossoverRankOneSignedRadialIntegral_eq_physical b y m hy Q₀ hQ₀,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  change ENNReal.ofReal (E*‖crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀‖*
    ‖g (crossoverPinnedRankOneProfile m z)‖) ≤ _
  rw [ENNReal.ofReal_mul (mul_nonneg (show 0≤E from Real.exp_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (show 0≤E from Real.exp_nonneg _)]
  change ENNReal.ofReal E*ENNReal.ofReal ‖crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀‖*
    ENNReal.ofReal ‖g (crossoverPinnedRankOneProfile m z)‖ ≤ _
  calc
    _ ≤ (ENNReal.ofReal E*crossoverRankOnePhysicalMixedRadialAbsolute (insert (Fin.last l) D) k a b y Q₀)*
        ENNReal.ofReal M := mul_le_mul'
      (mul_le_mul' le_rfl (ofReal_norm_crossoverRankOnePhysicalRegularRadialIntegral_le_mixed b y m hy Q₀ hQ₀ _ _ _))
      (ENNReal.ofReal_le_ofReal (hg _))
    _ = _ := mul_comm _ _

end NHBandPoisson
