module

public import NHBandPoisson.CrossoverArcCompanionDefectSector
public import NHBandPoisson.CrossoverRankOnePinnedWindingError

/-! Finite chart removal for the signed physical companion integral, uniform
over measurable complex tests in the unit ball. -/

@[expose] public noncomputable section

open Set Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "V" => Fin l → ℝ × ℝ

def crossoverArcCompanionSignedFactor (k : ℕ) (b y : J → ℝ) (a g : J → ℂ) (w gauge : ℂ) : ℂ :=
  ((Real.exp (-(k+1:ℝ)*periodicEnergy 0 b)*
    Real.exp (-crossoverArcSpatialBlockPinAction (1+k) a (crossoverArcPhysicalMassShares b))*
    ‖Complex.exp gauge‖^2 : ℝ):ℂ) * (crossoverArcCompanionRadialJacobian b*
      ∫ x, crossoverArcCenteredCompanionRadialIntegrand k b y a g w x
        ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ)))

theorem ofReal_norm_crossoverArcCompanionSignedFactor (k : ℕ) (b y : J → ℝ)
    (a g : J → ℂ) (w gauge : ℂ) :
    ENNReal.ofReal ‖crossoverArcCompanionSignedFactor k b y a g w gauge‖ =
      crossoverArcCompanionAbsoluteDensity k b y a g w gauge := by
  unfold crossoverArcCompanionSignedFactor crossoverArcCompanionAbsoluteDensity
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem measurable_crossoverArcCompanionSignedFactor (hl : 3≤l+1) (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) :
    Measurable (fun x : (J → ℝ) × (J → ℝ) ↦ crossoverArcCompanionSignedFactor k x.1 x.2 a g w gauge) := by
  let W := (k+1:ℝ)
  let : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
  let Ω := ((J → ℝ) × (J → ℝ)) × (J → ℝ)
  let r (x : Ω) (i : J) := (x.2 i:ℂ)
  have hr : Measurable r := measurable_pi_iff.mpr fun i ↦
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hb : Measurable (fun x : Ω ↦ x.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun x : Ω ↦ x.1.2) := measurable_snd.comp measurable_fst
  have hDet := continuous_id.matrix_det.measurable.comp (measurable_crossoverArcCenteredCompanionMatrix hl a g w hb hy hr)
  have hProd : Measurable (fun x : Ω ↦ ∏ i : J,(((‖a i+w*g i‖^2:ℝ):ℂ)+
      crossoverRankOneAngularFactor (x.1.2 ((finRotate (l+1)).symm i)) (x.1.2 i)*r x i)^k) := by
    apply Finset.measurable_prod
    intro i _
    have hp := (measurable_pi_apply ((finRotate (l+1)).symm i)).comp hy
    have hx := (measurable_pi_apply i).comp hy
    have hri := (measurable_pi_apply i).comp hr
    unfold crossoverRankOneAngularFactor
    fun_prop
  have hF : StronglyMeasurable (Function.uncurry (fun (p : (J→ℝ)×(J→ℝ)) r ↦
      crossoverArcCenteredCompanionRadialIntegrand k p.1 p.2 a g w r)) := (hProd.mul hDet).stronglyMeasurable
  have hI := (hF.integral_prod_right' (ν:=Measure.pi (fun _ : J ↦ expMeasure W))).measurable
  have hJac : Measurable (crossoverArcCompanionRadialJacobian (l:=l)) := by
    unfold crossoverArcCompanionRadialJacobian
    exact ((Complex.continuous_ofReal.measurable.comp continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable).const_mul _).mul_const _
  have hPin : Measurable (fun x : J→ℝ ↦ crossoverArcSpatialBlockPinAction (1+k) a x) := by
    unfold crossoverArcSpatialBlockPinAction crossoverRankOneAverageMass
    fun_prop
  have hP := hPin.comp (measurable_crossoverArcPhysicalMassShares.comp
    (measurable_fst : Measurable (Prod.fst : ((J→ℝ)×(J→ℝ))→_)))
  have hE := (continuous_periodicEnergy 0 (l+1)).measurable.comp
    (measurable_fst : Measurable (Prod.fst : ((J→ℝ)×(J→ℝ))→_))
  have hWeight := (((hE.const_mul (-(k+1:ℝ))).exp.mul hP.neg.exp).mul_const (‖Complex.exp gauge‖^2))
  exact (Complex.continuous_ofReal.measurable.comp hWeight).mul ((hJac.comp measurable_fst).mul hI)

def crossoverArcCompanionPinnedSignedFactor (m : ℤ) (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) (v : V) : ℂ :=
  crossoverArcCompanionSignedFactor k (crossoverPinnedRankOnePositive m v) (crossoverPinnedRankOneAngle m v) a g w gauge

theorem integrable_and_norm_integral_crossoverArcCompanionPrincipal_sub_regular_le
    (hl : 3≤l+1) (m : ℤ) (k : ℕ) (a g : J → ℂ) (w gauge : ℂ) {ε ρ : ℝ} (hρ : 2*ε≤ρ) (hπ : ρ≤Real.pi)
    (f : V → ℂ) (hf : Measurable f) (hf₁ : ∀ v, ‖f v‖≤1) :
    let Y (D : Finset J) := ∫⁻ v,crossoverArcCompanionDefectSector ε D k a g w gauge m v
    (∀ D,Y D≠⊤) →
    let F (v : V) := crossoverArcCompanionPinnedSignedFactor m k a g w gauge v*f v
    Integrable ((crossoverPinnedRankOnePrincipalChart m).indicator F) volume ∧
      ‖(∫ v : V,(crossoverPinnedRankOnePrincipalChart m).indicator F v)-
        (∫ v : V,(crossoverPinnedRankOneRegularChart m ρ).indicator F v)‖ ≤
        ∑ D ∈ (Finset.univ : Finset J).powerset.erase ∅,(Y D).toReal := by
  intro Y hTop F
  have hMeas : Measurable F := ((measurable_crossoverArcCompanionSignedFactor hl k a g w gauge).comp
    ((continuous_crossoverPinnedRankOnePositive m).measurable.prodMk
      (continuous_crossoverPinnedRankOneAngle m).measurable)).mul hf
  apply integrable_and_norm_integral_pinned_sub_regular_le_of_sectors m hρ hπ F (fun D ↦ (Y D).toReal)
  intro S hS hSub D d
  let B := S∩{v | d v=D}
  let G := B.indicator F
  have hB : MeasurableSet B := hS.inter (measurableSet_crossoverPinnedRankOneDefectIndices_eq m ε D)
  have hG : Measurable G := hMeas.indicator hB
  have hPoint (v : V) : ENNReal.ofReal ‖G v‖ ≤ crossoverArcCompanionDefectSector ε D k a g w gauge m v := by
    by_cases hv : v∈B
    · have h := mem_crossoverPinnedRankOneDefectSet_of_indices m ε (hSub hv.1)
      have hD : d v=D := hv.2
      change v∈crossoverPinnedRankOneDefectSet (2*Real.pi*(m:ℝ)) ε (d v) at h
      rw [hD] at h
      unfold G crossoverArcCompanionDefectSector
      rw [indicator_of_mem hv,indicator_of_mem h]
      unfold F
      rw [norm_mul]
      refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (hf₁ v))).trans_eq ?_
      exact ofReal_norm_crossoverArcCompanionSignedFactor _ _ _ _ _ _ _
    · unfold G
      simp only [indicator_of_notMem hv,norm_zero,ENNReal.ofReal_zero,zero_le]
  have hBd : (∫⁻ v,ENNReal.ofReal ‖G v‖)≤Y D := lintegral_mono hPoint
  have hFin : Integrable G volume := ⟨hG.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt hBd (lt_top_iff_ne_top.mpr (hTop D))⟩
  refine ⟨hFin,(norm_integral_le_integral_norm _).trans ?_⟩
  have h := ENNReal.toReal_mono (hTop D) hBd
  rw [← ofReal_integral_eq_lintegral_ofReal hFin.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  exact h

end NHBandPoisson
