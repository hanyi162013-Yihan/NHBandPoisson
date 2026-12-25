module

public import NHBandPoisson.CrossoverGaussianIndependentBlocks
public import NHBandPoisson.CrossoverIndependentIntervalLimit

/-! Disjoint intervals of independent innovation blocks can be
summed separately. Their joint weak limit is the product of their
individual block limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

theorem measurePreserving_crossoverInfinitePi_select {J E : Type*} [Fintype J] [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (i : J ↪ ℕ) :
    MeasurePreserving (fun (x : ℕ → E) (j : J) ↦ x (i j)) (Measure.infinitePi fun _ : ℕ ↦ ν)
      (Measure.pi fun _ : J ↦ ν) := by
  let S := (Finset.univ : Finset J).map i
  let e₀ : J ≃ ↥(Finset.univ : Finset J) :=
    ⟨fun j ↦ ⟨j,Finset.mem_univ j⟩,Subtype.val,fun _ ↦ rfl,fun j ↦ Subtype.ext rfl⟩
  let e : J ≃ S := e₀.trans (Finset.equivMap i Finset.univ)
  have hS : MeasurePreserving S.restrict (Measure.infinitePi fun _ : ℕ ↦ ν)
      (Measure.pi fun _ : S ↦ ν) := ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have hE := (measurePreserving_piCongrLeft (fun _ : J ↦ ν) e.symm).comp hS
  have hEq : (MeasurableEquiv.piCongrLeft (fun _ : J ↦ E) e.symm) ∘ S.restrict =
      fun (x : ℕ → E) (j : J) ↦ x (i j) := by
    funext x j
    have hp := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ ↦ E) (S.restrict x) (e j)
    rw [e.symm_apply_apply] at hp
    change (MeasurableEquiv.piCongrLeft (fun _ : J ↦ E) e.symm) (S.restrict x) j = _
    rw [hp]
    rfl
  exact hEq ▸ hE

def crossoverGaussianBlockInterval (d offset len : ℕ) (x : ℕ → ℝ) (j : Fin len) :=
  crossoverGaussianBlock d x (offset+j.val)

theorem measurePreserving_crossoverGaussianBlockIntervals {I : Type*} [Fintype I] {d : ℕ} (hd : 0<d)
    (b m : I → ℕ) (h : Function.Injective (fun p : (i : I) × Fin (m i) ↦ b p.1+p.2.val)) :
    MeasurePreserving (fun x i ↦ crossoverGaussianBlockInterval d (b i) (m i) x)
      crossoverInfiniteInnovationLaw (Measure.pi fun i ↦ Measure.pi fun _ : Fin (m i) ↦ crossoverGaussianBlockLaw d) := by
  let J := (i : I) × Fin (m i)
  let e : J ↪ ℕ := ⟨_,h⟩
  let ν := crossoverGaussianBlockLaw d
  let C := MeasurableEquiv.piCurry (fun (i : I) (_ : Fin (m i)) ↦ Fin d → ℝ)
  have hC : MeasurePreserving C (Measure.pi fun _ : J ↦ ν)
      (Measure.pi fun i ↦ Measure.pi fun _ : Fin (m i) ↦ ν) := by
    refine ⟨C.measurable,?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry (fun (i : I) (_ : Fin (m i)) ↦ ν)
  exact hC.comp ((measurePreserving_crossoverInfinitePi_select ν e).comp
    (measurePreserving_crossoverGaussianBlock hd))

theorem measurePreserving_crossoverGaussianBlockInterval {d : ℕ} (hd : 0<d) (b m : ℕ) :
    MeasurePreserving (crossoverGaussianBlockInterval d b m) crossoverInfiniteInnovationLaw
      (Measure.pi fun _ : Fin m ↦ crossoverGaussianBlockLaw d) :=
  (measurePreserving_crossoverInfinitePi_select (crossoverGaussianBlockLaw d)
    (⟨fun j : Fin m ↦ b+j.val,fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)⟩ : Fin m ↪ ℕ)).comp
      (measurePreserving_crossoverGaussianBlock hd)

def crossoverGaussianBlockIntervalSum {d : ℕ} {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (f : (Fin d → ℝ) → E) (b m : ℕ) (x : ℕ → ℝ) : E :=
  (Real.sqrt m)⁻¹ • ∑ j : Fin m, f (crossoverGaussianBlockInterval d b m x j)

theorem measurable_crossoverGaussianBlockIntervalSum {d : ℕ} (hd : 0<d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (Fin d → ℝ) → E) (hf : Measurable f) (b m : ℕ) :
    Measurable (crossoverGaussianBlockIntervalSum f b m) :=
  (Finset.measurable_fun_sum _ (fun j _ ↦ hf.comp
    ((measurable_pi_apply j).comp (measurePreserving_crossoverGaussianBlockInterval hd b m).measurable))).const_smul _

theorem map_crossoverGaussianBlockIntervalSum_eq_prefix {d : ℕ} (hd : 0<d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (Fin d → ℝ) → E) (hf : Measurable f) (b m : ℕ) :
    crossoverInfiniteInnovationLaw.map (crossoverGaussianBlockIntervalSum f b m) =
      crossoverInfiniteInnovationLaw.map (fun x ↦ (Real.sqrt m)⁻¹ •
        ∑ j ∈ Finset.range m, f (crossoverGaussianBlock d x j)) := by
  let S (z : Fin m → Fin d → ℝ) := (Real.sqrt m)⁻¹ • ∑ j, f (z j)
  have hS : Measurable S := (Finset.measurable_fun_sum _ fun j _ ↦ hf.comp (measurable_pi_apply j)).const_smul _
  have hMap (b : ℕ) : crossoverInfiniteInnovationLaw.map (crossoverGaussianBlockIntervalSum f b m) =
      (Measure.pi fun _ : Fin m ↦ crossoverGaussianBlockLaw d).map S := by
    let T := crossoverGaussianBlockInterval d b m
    have hT := measurePreserving_crossoverGaussianBlockInterval hd b m
    change crossoverInfiniteInnovationLaw.map (S ∘ T)=_
    rw [← Measure.map_map hS hT.measurable,hT.map_eq]
  rw [hMap b,← hMap 0]
  congr 1
  funext x
  unfold crossoverGaussianBlockIntervalSum
  change _ • (∑ j : Fin m, f (crossoverGaussianBlock d x (0+j.val))) = _
  simp only [Nat.zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (crossoverGaussianBlock d x j))]

theorem iIndepFun_crossoverGaussianBlockIntervalSum {I : Type*} [Fintype I] {d : ℕ} (hd : 0<d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (Fin d → ℝ) → E) (hf : Measurable f) (b m : I → ℕ)
    (h : Function.Injective (fun p : (i : I) × Fin (m i) ↦ b p.1+p.2.val)) :
    iIndepFun (fun i ↦ crossoverGaussianBlockIntervalSum f (b i) (m i)) crossoverInfiniteInnovationLaw := by
  let ν (i : I) := Measure.pi (fun _ : Fin (m i) ↦ crossoverGaussianBlockLaw d)
  let S (i : I) (z : Fin (m i) → Fin d → ℝ) := (Real.sqrt (m i))⁻¹ • ∑ j, f (z j)
  let T (x : ℕ → ℝ) (i : I) := crossoverGaussianBlockInterval d (b i) (m i) x
  let F (z : ∀ i, Fin (m i) → Fin d → ℝ) (i : I) := S i (z i)
  have hT : MeasurePreserving T crossoverInfiniteInnovationLaw (Measure.pi ν) :=
    measurePreserving_crossoverGaussianBlockIntervals hd b m h
  have hS (i : I) : Measurable (S i) :=
    (Finset.measurable_fun_sum _ fun j _ ↦ hf.comp (measurable_pi_apply j)).const_smul _
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦ (hS i).comp (measurable_pi_apply i)
  have hI : iIndepFun (fun i z ↦ F z i) (Measure.pi ν) :=
    iIndepFun_pi (μ:=ν) (X:=S) (fun i ↦ (hS i).aemeasurable)
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i ↦ (measurable_crossoverGaussianBlockIntervalSum hd f hf (b i) (m i)).aemeasurable)).mpr
  change crossoverInfiniteInnovationLaw.map (F ∘ T) =
    Measure.pi fun i ↦ crossoverInfiniteInnovationLaw.map ((fun z ↦ F z i) ∘ T)
  rw [← Measure.map_map hF hT.measurable,hT.map_eq]
  have hLaw := hI.map_fun_eq_pi_map (fun i ↦ ((hS i).comp (measurable_pi_apply i)).aemeasurable)
  change (Measure.pi ν).map F = Measure.pi (fun i ↦ (Measure.pi ν).map (fun z ↦ F z i)) at hLaw
  rw [hLaw]
  congr 1
  funext i
  have hFi : Measurable (fun z ↦ F z i) := (measurable_pi_apply i).comp hF
  rw [← Measure.map_map hFi hT.measurable,hT.map_eq]

theorem tendstoInDistribution_crossoverGaussianBlockIntervalsSum {I : Type*} [Fintype I]
    {d : ℕ} (hd : 0<d)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (Fin d → ℝ) → E) (hf : Measurable f) (ν : Measure E) [IsProbabilityMeasure ν]
    (hCLT : TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹ •
      ∑ j ∈ Finset.range n, f (crossoverGaussianBlock d x j))
      atTop (id : E → E) (fun _ ↦ crossoverInfiniteInnovationLaw) ν)
    (b m : ℕ → I → ℕ)
    (hDisj : ∀ n, Function.Injective (fun p : (i : I) × Fin (m n i) ↦ b n p.1+p.2.val))
    (hm : ∀ i, Tendsto (fun n ↦ m n i) atTop atTop) :
    TendstoInDistribution (fun n x ↦ toLp 2 (fun i ↦ crossoverGaussianBlockIntervalSum f (b n i) (m n i) x))
      atTop (fun z : I → E ↦ toLp 2 z) (fun _ ↦ crossoverInfiniteInnovationLaw) (Measure.pi fun _ : I ↦ ν) := by
  apply tendstoInDistribution_crossoverIndependentFamily
  · exact fun n i ↦ measurable_crossoverGaussianBlockIntervalSum hd f hf (b n i) (m n i)
  · exact fun n ↦ iIndepFun_crossoverGaussianBlockIntervalSum hd f hf (b n) (m n) (hDisj n)
  · intro i
    apply TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (measurable_crossoverGaussianBlockIntervalSum hd f hf (b n i) (m n i)).aemeasurable)
      measurable_id.aemeasurable
    intro t
    simp_rw [map_crossoverGaussianBlockIntervalSum_eq_prefix hd f hf]
    exact (hCLT.tendsto_charFun t).comp (hm i)

end NHBandPoisson
