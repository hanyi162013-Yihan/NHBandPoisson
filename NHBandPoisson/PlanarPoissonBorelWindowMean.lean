module

public import NHBandPoisson.PlanarPoissonWindowCounts

/-! The constructed Poisson counting measure has exactly Lebesgue
intensity on every planar Borel set. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    (∫⁻ n : ℕ,(n:ℝ≥0∞) ∂poissonMeasure r)=(r:ℝ≥0∞) := by
  let f (n : ℕ) := (n:ℝ)
  let p (n : ℕ) := Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)
  have hShift (n : ℕ) : p (n+1)*f (n+1)=(r:ℝ)*p n := by
    unfold p f
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
    have h₁ : (↑(n+1):ℝ)≠0 := by positivity
    have h₂ : (↑n.factorial:ℝ)≠0 := by positivity
    field_simp
  have hShiftSum : HasSum (fun n ↦ p (n+1)*f (n+1)) (r:ℝ) := by
    simp only [hShift]
    simpa only [p,mul_one] using (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
  have hSum : HasSum (fun n ↦ p n*f n) (r:ℝ) := by
    have h := (hasSum_nat_add_iff (f := fun n ↦ p n*f n) 1).mp hShiftSum
    rw [Finset.sum_range_one,show f 0=0 by simp [f],mul_zero,add_zero] at h
    exact h
  have hI : Integrable f (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    have he' (n : ℕ) : ‖f n‖=f n := Real.norm_of_nonneg (Nat.cast_nonneg n)
    simp_rw [he']
    exact hSum.summable
  have he : (∫ n,f n ∂poissonMeasure r)=(r:ℝ) := by
    rw [integral_poissonMeasure]
    exact hSum.tsum_eq
  have h := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun n ↦ Nat.cast_nonneg n)
  rw [he] at h
  simpa only [f,ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal] using h.symm

namespace PlanarPoissonWindow

theorem atoms_apply_eq_indicator_sum {m : ℕ} (p : State m) {B : Set ℂ}
    (hB : MeasurableSet B) :
    atoms p B=∑ i∈Finset.range p.1,B.indicator (1:ℂ→ℝ≥0∞) (p.2 i:ℂ) := by
  simp only [atoms,Measure.finsetSum_apply,Measure.dirac_apply' _ hB]

theorem measurable_atoms_apply (m : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun p : State m ↦ atoms p B) := by
  apply measurable_from_prod_countable_right
  intro n
  simp_rw [atoms_apply_eq_indicator_sum _ hB]
  exact Finset.measurable_fun_sum _ (fun i _ ↦
    (measurable_const.indicator hB).comp (measurable_subtype_coe.comp (measurable_pi_apply i)))

theorem lintegral_atoms_apply (m : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    (∫⁻ p : State m,atoms p B ∂law m)=volume (B∩region m) := by
  let πm := Measure.infinitePi (fun _ : ℕ ↦ positions m)
  let q := (volume (region m))⁻¹*volume (B∩region m)
  let F (z : ℂ) := B.indicator (1:ℂ→ℝ≥0∞) z
  have hF : Measurable F := measurable_const.indicator hB
  have hPos : (∫⁻ x : support m,F (x:ℂ) ∂positions m)=q := by
    rw [← lintegral_map hF measurable_subtype_coe,map_positions,lintegral_smul_measure]
    unfold F q
    rw [lintegral_indicator_one hB,Measure.restrict_apply hB,smul_eq_mul]
  have hPos' (i : ℕ) : (∫⁻ x : ℕ→support m,F (x i:ℂ) ∂πm)=q := by
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ positions m) i).lintegral_comp
      (hF.comp measurable_subtype_coe)
    exact h.trans hPos
  have hN (n : ℕ) : (∫⁻ x : ℕ→support m,atoms (m:=m) (n,x) B ∂πm)=(n:ℝ≥0∞)*q := by
    simp_rw [atoms_apply_eq_indicator_sum _ hB]
    change (∫⁻ x : ℕ→support m,∑ i∈Finset.range n,F (x i:ℂ) ∂πm)=_
    have hm (i : ℕ) : Measurable (fun x : ℕ→support m ↦ F (x i:ℂ)) :=
      hF.comp (measurable_subtype_coe.comp (measurable_pi_apply i))
    rw [lintegral_finsetSum _ (fun i _ ↦ hm i)]
    simp only [hPos',Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change (∫⁻ p : State m,atoms p B ∂(poissonMeasure (rate m)).prod πm)=_
  rw [lintegral_prod _ (measurable_atoms_apply m hB).aemeasurable]
  simp_rw [hN]
  rw [lintegral_mul_const _ Measurable.of_discrete,lintegral_natCast_poissonMeasure]
  unfold rate q
  rw [ENNReal.coe_toNNReal (area_ne_top m),← mul_assoc,
    ENNReal.mul_inv_cancel (area_ne_zero m) (area_ne_top m),one_mul]

end PlanarPoissonWindow

namespace PlanarPoissonSample

open PlanarPoissonWindow

theorem measurable_atoms_apply {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (fun x : State ↦ atoms x B) := by
  simp_rw [atoms,Measure.sum_apply _ hB]
  exact Measurable.tsum (fun m ↦ (PlanarPoissonWindow.measurable_atoms_apply m hB).comp
    (measurable_pi_apply m))

theorem lintegral_atoms_apply {B : Set ℂ} (hB : MeasurableSet B) :
    (∫⁻ x : State,atoms x B ∂law)=volume B := by
  have hUnion : (⋃ m : ℕ,B∩region m)=B := by
    ext z
    constructor
    · intro hz
      obtain ⟨m,hm⟩ := mem_iUnion.mp hz
      exact hm.1
    · intro hz
      let m := ⌊‖z‖⌋₊
      exact mem_iUnion.mpr ⟨m,hz,Nat.floor_le (norm_nonneg _),Nat.lt_floor_add_one _⟩
  have hD : Pairwise (fun i j : ℕ ↦ Disjoint (B∩region i) (B∩region j)) :=
    fun i j hij ↦ (pairwise_disjoint_region hij).mono inter_subset_right inter_subset_right
  simp_rw [atoms,Measure.sum_apply _ hB]
  have hm (m : ℕ) : AEMeasurable (fun x : State ↦ PlanarPoissonWindow.atoms (x m) B) law :=
    ((PlanarPoissonWindow.measurable_atoms_apply m hB).comp (measurable_pi_apply m)).aemeasurable
  rw [lintegral_tsum hm]
  have he (m : ℕ) :
      (∫⁻ x : State,PlanarPoissonWindow.atoms (x m) B ∂law)=volume (B∩region m) := by
    have h := (measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).lintegral_comp
      (PlanarPoissonWindow.measurable_atoms_apply m hB)
    exact h.trans (PlanarPoissonWindow.lintegral_atoms_apply m hB)
  simp_rw [he]
  rw [← measure_iUnion hD (fun m ↦ hB.inter (measurableSet_region m)),hUnion]

end PlanarPoissonSample

end NHBandPoisson
