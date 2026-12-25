module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi

/-! Nonoverlapping blocks of the innovations carry a product law,
so the independent block approximation admits the ordinary CLT. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverInfiniteInnovationLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

def crossoverGaussianBlockLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)

instance isProbabilityMeasure_crossoverInfiniteInnovationLaw : IsProbabilityMeasure crossoverInfiniteInnovationLaw := by
  unfold crossoverInfiniteInnovationLaw
  infer_instance

instance isProbabilityMeasure_crossoverGaussianBlockLaw (d : ℕ) :
    IsProbabilityMeasure (crossoverGaussianBlockLaw d) := by
  unfold crossoverGaussianBlockLaw
  infer_instance

def crossoverGaussianBlock (d : ℕ) (x : ℕ → ℝ) (j : ℕ) (k : Fin d) : ℝ :=
  x (j*d+k.val)

theorem measurable_crossoverGaussianBlock (d : ℕ) :
    Measurable (crossoverGaussianBlock d) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

theorem measurePreserving_crossoverGaussianBlock {d : ℕ} (hd : 0<d) :
    MeasurePreserving (crossoverGaussianBlock d) crossoverInfiniteInnovationLaw
      (Measure.infinitePi (fun _ : ℕ ↦ crossoverGaussianBlockLaw d)) := by
  let : NeZero d := ⟨hd.ne'⟩
  let e := Nat.divModEquiv d
  let R := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin d ↦ ℝ) e
  let C := MeasurableEquiv.curry ℕ (Fin d) ℝ
  have hR : MeasurePreserving R crossoverInfiniteInnovationLaw
      (Measure.infinitePi (fun _ : ℕ × Fin d ↦ gaussianReal 0 1)) :=
    ⟨R.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin d ↦ gaussianReal 0 1) e⟩
  have hC : MeasurePreserving C (Measure.infinitePi (fun _ : ℕ × Fin d ↦ gaussianReal 0 1))
      (Measure.infinitePi (fun _ : ℕ ↦ crossoverGaussianBlockLaw d)) := by
    refine ⟨C.measurable,?_⟩
    unfold crossoverGaussianBlockLaw
    rw [Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin d) ↦ gaussianReal 0 1)]
    simp only [Measure.infinitePi_eq_pi]
  have he : C ∘ R = crossoverGaussianBlock d := by
    funext x j k
    change R x (j,k)=_
    have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ) x (e.symm (j,k))
    rw [e.apply_symm_apply] at h
    exact h
  exact he ▸ hC.comp hR

theorem measurePreserving_crossoverGaussianBlock_apply {d : ℕ} (hd : 0<d) (j : ℕ) :
    MeasurePreserving (fun x ↦ crossoverGaussianBlock d x j) crossoverInfiniteInnovationLaw
      (crossoverGaussianBlockLaw d) := by
  refine ⟨measurable_pi_iff.mp (measurable_crossoverGaussianBlock d) j,?_⟩
  change crossoverInfiniteInnovationLaw.map ((fun x : ℕ → Fin d → ℝ ↦ x j) ∘ crossoverGaussianBlock d) = _
  rw [← Measure.map_map (measurable_pi_apply j) (measurable_crossoverGaussianBlock d),
    (measurePreserving_crossoverGaussianBlock hd).map_eq,Measure.infinitePi_map_eval]

theorem iIndepFun_crossoverGaussianBlock {d : ℕ} (hd : 0<d) :
    iIndepFun (fun j x ↦ crossoverGaussianBlock d x j) crossoverInfiniteInnovationLaw := by
  have hM := measurePreserving_crossoverGaussianBlock hd
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j ↦ (measurePreserving_crossoverGaussianBlock_apply hd j).measurable)).mpr ?_
  rw [hM.map_eq]
  exact congrArg Measure.infinitePi (funext fun j ↦ (measurePreserving_crossoverGaussianBlock_apply hd j).map_eq.symm)

theorem tendstoInDistribution_crossoverGaussianBlockSum {d : ℕ} (hd : 0<d) (f : (Fin d → ℝ) → ℝ)
    (hf : Measurable f) (h₂ : MemLp f 2 (crossoverGaussianBlockLaw d))
    (h₀ : (∫ x, f x ∂crossoverGaussianBlockLaw d)=0) :
    TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦
      (Real.sqrt n)⁻¹ * ∑ j ∈ Finset.range n, f (crossoverGaussianBlock d x j))
      atTop (id : ℝ → ℝ) (fun _ ↦ crossoverInfiniteInnovationLaw)
      (gaussianReal 0 (variance f (crossoverGaussianBlockLaw d)).toNNReal) := by
  let μ := crossoverInfiniteInnovationLaw
  let ν := crossoverGaussianBlockLaw d
  let X (j : ℕ) (x : ℕ → ℝ) := f (crossoverGaussianBlock d x j)
  have hMP (j : ℕ) := measurePreserving_crossoverGaussianBlock_apply hd j
  have hM (j : ℕ) : Measurable (X j) := hf.comp (hMP j).measurable
  have hI : iIndepFun X μ := (iIndepFun_crossoverGaussianBlock hd).comp (fun _ ↦ f) (fun _ ↦ hf)
  have hLaw (j : ℕ) : μ.map (X j)=ν.map f := by
    change μ.map (f ∘ fun x ↦ crossoverGaussianBlock d x j) = _
    rw [← Measure.map_map hf (hMP j).measurable,(hMP j).map_eq]
  have hId (j : ℕ) : IdentDistrib (X j) (X 0) μ μ :=
    ⟨(hM j).aemeasurable,(hM 0).aemeasurable,(hLaw j).trans (hLaw 0).symm⟩
  have hL : MemLp (X 0) 2 μ := h₂.comp_measurePreserving (hMP 0)
  have hVar : variance (X 0) μ=variance f ν := by
    change variance (f ∘ fun x ↦ crossoverGaussianBlock d x 0) μ=_
    rw [← variance_map hf.aemeasurable (hMP 0).aemeasurable,(hMP 0).map_eq]
  have hMean : (∫ x, X 0 x ∂μ)=0 := by
    have h := integral_map (μ := μ) (hMP 0).aemeasurable hf.aestronglyMeasurable
    rw [(hMP 0).map_eq,h₀] at h
    exact h.symm
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (variance (X 0) μ).toNNReal)
      (gaussianReal 0 (variance f ν).toNNReal) :=
    ⟨measurable_id.aemeasurable,by rw [Measure.map_id,hVar]⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL hI hId
  simpa only [hMean,mul_zero,sub_zero,X,μ,ν] using h

end NHBandPoisson
