module

public import NHBandPoisson.WindowFactorialDensities
public import NHBandPoisson.PlanarVagueMeasureEmbedding

/-! The first two factorial densities determine the product of two
linear statistics on a window, including the diagonal contribution. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def planarLinearStatistic (f : ℂ→ℝ) (p : PlanarVagueMeasure) : ℝ :=
  ∫ z,f z ∂p.measure

theorem measurable_planarLinearStatistic {f : ℂ→ℝ} (hf : Measurable f) (hf₀ : ∀ z,0≤f z) :
    Measurable (planarLinearStatistic f) := by
  have he (p : PlanarVagueMeasure) : planarLinearStatistic f p=
      (∫⁻ z,ENNReal.ofReal (f z) ∂p.measure).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall hf₀) hf.aestronglyMeasurable
  rw [show planarLinearStatistic f = _ from funext he]
  exact ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral hf.ennreal_ofReal).comp PlanarVagueMeasure.measurable_measure)

theorem planarLinearStatistic_configuration (f : ℂ→ℝ) (p : WindowConfigurationState) :
    planarLinearStatistic f (FinitePlanarPoisson.configuration p)=
      ((windowStatePoints p).map f).sum := by
  unfold planarLinearStatistic
  rw [FinitePlanarPoisson.measure_configuration,integral_finsetSum_measure (fun _ _ ↦ integrable_dirac enorm_lt_top)]
  simp only [integral_dirac,windowStatePoints,List.map_ofFn,List.sum_ofFn,comp_apply]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ f (p.2 i)) p.1).symm

private def listMixedPairStatistic (f g : ℂ→ℝ) (l : List ℂ) : ℝ :=
  (l.map f).sum*(l.map g).sum-(l.map (fun z ↦ f z*g z)).sum

private theorem listMixedPairStatistic_pair (f g : ℂ→ℝ) (a b : ℂ) :
    listMixedPairStatistic f g [a,b]=f a*g b+f b*g a := by
  simp [listMixedPairStatistic]
  ring

private theorem sum_mixedPairStatistic_sublists (f g : ℂ→ℝ) (l : List ℂ) :
    ((l.sublistsLen 2).map (listMixedPairStatistic f g)).sum=listMixedPairStatistic f g l := by
  induction l with
  | nil => simp [listMixedPairStatistic]
  | cons a l ih =>
    have hSum (t : List ℂ) : (t.map (fun b ↦ f a*g b+f b*g a)).sum=
        f a*(t.map g).sum+(t.map f).sum*g a := by
      induction t with
      | nil => simp
      | cons b t ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        ring
    rw [show (2:ℕ)=1+1 by decide,List.sublistsLen_succ_cons,List.map_append,List.sum_append,
      ih,List.sublistsLen_one]
    rw [List.map_map,List.map_map,show (listMixedPairStatistic f g ∘ List.cons a) ∘ (fun b : ℂ ↦ [b]) =
      (fun b ↦ f a*g b+f b*g a) from funext fun b ↦ listMixedPairStatistic_pair f g a b,
      List.map_reverse,List.sum_reverse,hSum]
    simp only [listMixedPairStatistic,List.map_cons,List.sum_cons]
    ring

private theorem windowSubconfigurationSum_one (f : ℂ→ℝ) (p : WindowConfigurationState) :
    windowSubconfigurationSum (fun l ↦ (l.map f).sum) 1 p=((windowStatePoints p).map f).sum := by
  unfold windowSubconfigurationSum
  rw [List.sublistsLen_one,List.map_map]
  change ((windowStatePoints p).reverse.map (fun z ↦ ([z].map f).sum)).sum=_
  simp

theorem integral_planarLinearStatistic_of_factorialDensity {μ : Measure WindowConfigurationState}
    {σ : Measure ℂ} {r : (Fin 1→ℂ)→ℝ} (h : HasWindowFactorialDensityAt μ σ 1 r)
    {f : ℂ→ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z,|f z|≤C) :
    (∫ p,planarLinearStatistic f (FinitePlanarPoisson.configuration p) ∂μ)=
      ∫ x,f (x 0)*r x ∂windowTupleMeasure σ 1 := by
  let a (l : List ℂ) := (l.map f).sum
  have hSingle (x : Fin 1→ℂ) : a (List.ofFn x)=f (x 0) := by
    rw [List.ofFn_succ,List.ofFn_zero]
    simp [a]
  have ha := h.test a (fun _ _ h ↦ (h.map _).sum_eq)
    (by simp_rw [hSingle]; exact hf.comp (measurable_pi_apply 0)) ⟨C,fun l hl ↦ by
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hl
      simpa [a] using hC z⟩
  simpa only [a,windowSubconfigurationSum_one,← planarLinearStatistic_configuration f,hSingle,
    Nat.factorial_one,Nat.cast_one,div_one] using ha.2

theorem planarLinearStatistic_configuration_le {f : ℂ→ℝ}
    {C : ℝ} (hC : ∀ z,f z≤C) (p : WindowConfigurationState) :
    planarLinearStatistic f (FinitePlanarPoisson.configuration p)≤C*(p.1:ℝ) := by
  rw [planarLinearStatistic_configuration,windowStatePoints,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin p.1,C := Finset.sum_le_sum fun _ _ ↦ hC _
    _ = _ := by simp [mul_comm]

private theorem listMixedPairStatistic_ofFn (f g : ℂ→ℝ) (x : Fin 2→ℂ) :
    listMixedPairStatistic f g (List.ofFn x)=f (x 0)*g (x 1)+f (x 1)*g (x 0) := by
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  exact listMixedPairStatistic_pair f g _ _

theorem integral_product_planarLinearStatistic_of_factorialDensities
    {μ : Measure WindowConfigurationState} {σ : Measure ℂ}
    {r₁ : (Fin 1→ℂ)→ℝ} {r₂ : (Fin 2→ℂ)→ℝ}
    (h₁ : HasWindowFactorialDensityAt μ σ 1 r₁) (h₂ : HasWindowFactorialDensityAt μ σ 2 r₂)
    {f g : ℂ→ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ z,|f z|≤C) (hD : ∀ z,|g z|≤D) :
    (∫ p,planarLinearStatistic f (FinitePlanarPoisson.configuration p)*
          planarLinearStatistic g (FinitePlanarPoisson.configuration p) ∂μ) =
      (∫ x,f (x 0)*g (x 0)*r₁ x ∂windowTupleMeasure σ 1)+
      (∫ x,(f (x 0)*g (x 1)+f (x 1)*g (x 0))*r₂ x ∂windowTupleMeasure σ 2)/2 := by
  let a (l : List ℂ) := (l.map (fun z ↦ f z*g z)).sum
  let b := listMixedPairStatistic f g
  have hSingle (x : Fin 1→ℂ) : a (List.ofFn x)=f (x 0)*g (x 0) := by
    rw [List.ofFn_succ,List.ofFn_zero]
    simp [a]
  have hAb (z w : ℂ) : |f z*g w|≤C*D := by
    rw [abs_mul]
    exact mul_le_mul (hC z) (hD w) (abs_nonneg _) ((abs_nonneg _).trans (hC z))
  have ha := h₁.test a (fun _ _ h ↦ (h.map _).sum_eq)
    (by simp_rw [hSingle]; exact (hf.mul hg).comp (measurable_pi_apply 0)) ⟨C*D,fun l hl ↦ by
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hl
      simpa [a] using hAb z z⟩
  have hb := h₂.test b (fun _ _ h ↦ by
      unfold b listMixedPairStatistic
      rw [(h.map f).sum_eq,(h.map g).sum_eq,(h.map (fun z ↦ f z*g z)).sum_eq])
    (by
      simp_rw [b,listMixedPairStatistic_ofFn]
      exact ((hf.comp (measurable_pi_apply 0)).mul (hg.comp (measurable_pi_apply 1))).add
        ((hf.comp (measurable_pi_apply 1)).mul (hg.comp (measurable_pi_apply 0))))
    ⟨2*(C*D),fun l hl ↦ by
      obtain ⟨z,w,rfl⟩ := List.length_eq_two.mp hl
      change |listMixedPairStatistic f g [z,w]|≤_
      rw [listMixedPairStatistic_pair]
      exact (abs_add_le _ _).trans ((add_le_add (hAb z w) (hAb w z)).trans_eq (by ring))⟩
  have hEq (p : WindowConfigurationState) :
      planarLinearStatistic f (FinitePlanarPoisson.configuration p)*
        planarLinearStatistic g (FinitePlanarPoisson.configuration p)=
          windowSubconfigurationSum a 1 p+windowSubconfigurationSum b 2 p := by
    rw [planarLinearStatistic_configuration f,planarLinearStatistic_configuration g,
      windowSubconfigurationSum_one (fun z ↦ f z*g z)]
    unfold windowSubconfigurationSum b
    rw [sum_mixedPairStatistic_sublists]
    unfold listMixedPairStatistic
    ring
  simp_rw [hEq]
  rw [integral_add ha.1 hb.1,ha.2,hb.2]
  simp only [hSingle,b,listMixedPairStatistic_ofFn,Nat.factorial_one,Nat.cast_one,div_one]
  norm_num

end NHBandPoisson
