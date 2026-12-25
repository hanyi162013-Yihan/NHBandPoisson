module

public import NHBandPoisson.LocallyFiniteObservation
public import NHBandPoisson.PhysicalBarycenterFiniteObservation
public import NHBandPoisson.PlanarPoissonLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! A Poisson sample on an annulus carries independent uniform
locations and both orientations at every sampled point. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev MarkedVagueSpectrum := LocallyFiniteBorelObservation OrientedBarycenterPoint

def markedSpatialLaplaceKernel (f : CompactLaplaceTest OrientedBarycenterPoint) (p : ℂ×ℝ) : ℝ :=
  1-Real.exp (-(f.val (false,p)+f.val (true,p)))

theorem continuous_markedSpatialLaplaceKernel (f : CompactLaplaceTest OrientedBarycenterPoint) :
    Continuous (markedSpatialLaplaceKernel f) := by
  have h (b : Bool) : Continuous (fun p : ℂ×ℝ ↦ f.val (b,p)) :=
    f.val.continuous.comp (continuous_const.prodMk continuous_id)
  exact continuous_const.sub (((h false).add (h true)).neg.rexp)

theorem markedSpatialLaplaceKernel_mem_unitInterval (f : CompactLaplaceTest OrientedBarycenterPoint)
    (p : ℂ×ℝ) : markedSpatialLaplaceKernel f p∈Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (f.property _) (f.property _)))),
    sub_le_self _ (Real.exp_pos _).le⟩

def markedSpatialLaplaceIntensity (f : CompactLaplaceTest OrientedBarycenterPoint) (w : ℂ) : ℝ :=
  ∫ t,markedSpatialLaplaceKernel f (w,t) ∂uniformBlockLocationLaw

theorem measurable_markedSpatialLaplaceIntensity (f : CompactLaplaceTest OrientedBarycenterPoint) :
    Measurable (markedSpatialLaplaceIntensity f) :=
  (continuous_markedSpatialLaplaceKernel f).stronglyMeasurable.integral_prod_right'.measurable

theorem markedSpatialLaplaceIntensity_mem_unitInterval (f : CompactLaplaceTest OrientedBarycenterPoint)
    (w : ℂ) : markedSpatialLaplaceIntensity f w∈Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun t ↦ (markedSpatialLaplaceKernel_mem_unitInterval f (w,t)).1),?_⟩
  let K (t : ℝ) := markedSpatialLaplaceKernel f (w,t)
  have hCont : Continuous K := (continuous_markedSpatialLaplaceKernel f).comp (continuous_const.prodMk continuous_id)
  have hI : Integrable K uniformBlockLocationLaw := by
    apply Integrable.of_bound hCont.aestronglyMeasurable 1
    apply ae_of_all
    intro t
    have h := markedSpatialLaplaceKernel_mem_unitInterval f (w,t)
    change ‖markedSpatialLaplaceKernel f (w,t)‖≤1
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  exact (integral_mono hI (integrable_const _) (fun t ↦
    (markedSpatialLaplaceKernel_mem_unitInterval f (w,t)).2)).trans_eq (by simp [measureReal_def])

namespace MarkedPoissonAnnulus

open PlanarPoissonWindow

abbrev State (m : ℕ) := PoissonIIDSample (support m×ℝ)

def law (m : ℕ) : Measure (State m) :=
  poissonIIDLaw (rate m) ((positions m).prod uniformBlockLocationLaw)

instance (m : ℕ) : IsProbabilityMeasure (law m) :=
  inferInstanceAs (IsProbabilityMeasure (poissonIIDLaw (rate m) ((positions m).prod uniformBlockLocationLaw)))

def atoms (m : ℕ) (p : State m) : FiniteBorelObservation OrientedBarycenterPoint :=
  FiniteBorelObservation.ofAtoms (Finset.univ : Finset (Bool×Fin p.1))
    (fun i ↦ (i.1,((p.2 i.2.val).1.val,(p.2 i.2.val).2)))

def configuration (m : ℕ) (p : State m) : MarkedVagueSpectrum := finite (atoms m p)

theorem continuous_configuration (m : ℕ) : Continuous (configuration m) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  apply (continuous_finite_ofAtoms (Finset.univ : Finset (Bool×Fin n))).comp
  exact continuous_pi fun (i : Bool×Fin n) ↦ continuous_const.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i.2.val))).prodMk
      (continuous_snd.comp (continuous_apply i.2.val)))

def pairTest {m : ℕ} (f : C_c(OrientedBarycenterPoint,ℝ)) (p : support m×ℝ) : ℝ :=
  f (false,(p.1.val,p.2))+f (true,(p.1.val,p.2))

theorem testIntegral_configuration {m : ℕ} (p : State m) (f : C_c(OrientedBarycenterPoint,ℝ)) :
    testIntegral f (configuration m p)=∑ i∈Finset.range p.1,pairTest f (p.2 i) := by
  unfold configuration atoms
  rw [testIntegral_finite_ofAtoms,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ j : Fin p.1,f (true,((p.2 j.val).1.val,(p.2 j.val).2)))+
    (∑ j : Fin p.1,f (false,((p.2 j.val).1.val,(p.2 j.val).2)))=_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f (true,((p.2 j).1.val,(p.2 j).2))),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f (false,((p.2 j).1.val,(p.2 j).2)))]
  unfold pairTest
  rw [Finset.sum_add_distrib,add_comm]

theorem integral_configuration_laplace (m : ℕ) (f : CompactLaplaceTest OrientedBarycenterPoint) :
    (∫ p,(laplace (configuration m p) f:ℝ) ∂law m)=
      Real.exp (-(∫ w in region m,markedSpatialLaplaceIntensity f w)) := by
  let ν := (positions m).prod uniformBlockLocationLaw
  let K (p : support m×ℝ) := markedSpatialLaplaceKernel f (p.1.val,p.2)
  have hCont (b : Bool) : Continuous (fun p : support m×ℝ ↦ f.val (b,(p.1.val,p.2))) :=
    f.val.continuous.comp (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hf : Measurable (pairTest (m:=m) f.val) := ((hCont false).add (hCont true)).measurable
  have h0 (p : support m×ℝ) : 0≤pairTest f.val p := add_nonneg (f.property _) (f.property _)
  have hE (p : State m) : (laplace (configuration m p) f:ℝ)=poissonIIDLaplace (pairTest f.val) p := by
    change Real.exp (-testIntegral f.val (configuration m p))=_
    rw [testIntegral_configuration]
    rfl
  simp_rw [hE]
  change (∫ p,poissonIIDLaplace (pairTest f.val) p ∂poissonIIDLaw (rate m) ν)=_
  rw [integral_poissonIIDLaplace (rate m) ν hf h0]
  have hKi : Integrable K ν := by
    apply Integrable.of_bound
      ((continuous_markedSpatialLaplaceKernel f).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).aestronglyMeasurable 1
    apply ae_of_all
    intro p
    have hp := markedSpatialLaplaceKernel_mem_unitInterval f (p.1.val,p.2)
    change ‖markedSpatialLaplaceKernel f (p.1.val,p.2)‖≤1
    rw [Real.norm_of_nonneg hp.1]
    exact hp.2
  change Real.exp (-((rate m:ℝ)*(∫ p,K p ∂ν)))=_
  rw [integral_prod _ hKi]
  change Real.exp (-((rate m:ℝ)*(∫ p : support m,markedSpatialLaplaceIntensity f p.val ∂positions m)))=_
  rw [← integral_map (μ:=positions m) measurable_subtype_coe.aemeasurable
    (measurable_markedSpatialLaplaceIntensity f).aestronglyMeasurable,map_positions,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul]
  have hM : (volume (region m)).toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨area_ne_zero m,area_ne_top m⟩
  change Real.exp (-((volume (region m)).toReal*(((volume (region m)).toReal)⁻¹*
    (∫ w in region m,markedSpatialLaplaceIntensity f w))))=_
  rw [← mul_assoc,mul_inv_cancel₀ hM,one_mul]

end MarkedPoissonAnnulus

end NHBandPoisson
