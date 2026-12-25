module

public import NHBandPoisson.MarkedPoissonMembershipCountLaw
public import NHBandPoisson.MarkedPoissonNestedWindowBinomial

/-! Given the total count in a spectral window, the number located in
a Borel location set has an exact binomial law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal NNReal unitInterval

namespace NHBandPoisson.MarkedPoissonSample

def locationProbability (T : Set ℝ) : I :=
  ⟨uniformBlockLocationLaw.real T, measureReal_nonneg, by
    simpa using (measureReal_mono (μ := uniformBlockLocationLaw) (subset_univ T))⟩

theorem markedVagueCount_natCast_eq_atoms_of_spectralBound (x : State)
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D)
    {B : Set ℂ} (hBb : Bornology.IsBounded B) (hSub : ∀ p ∈ D, p.2.1 ∈ B) :
    (markedVagueCount D (configuration x) : ℝ≥0∞) = atoms x D := by
  obtain ⟨n, hn⟩ := exists_nat_atoms_apply_of_spectralBound x hD hBb hSub
  change (⌊(atoms x D).toReal⌋₊ : ℝ≥0∞) = _
  rw [hn, ENNReal.toReal_natCast, Nat.floor_natCast]

theorem spectralWindowCount_eq_add_markedCompl (x : State) (b : Bool) {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {T : Set ℝ} (hT : MeasurableSet T) :
    spectralWindowCount B x =
      markedVagueCount (orientedSpectralWindow b B T) (configuration x) +
        markedVagueCount (orientedSpectralWindow b B Tᶜ) (configuration x) := by
  let U := orientedSpectralWindow b B T
  let V := orientedSpectralWindow b B Tᶜ
  let E := orientedSpectralWindow b B univ
  have hU : MeasurableSet U := measurableSet_orientedSpectralWindow b hB hT
  have hV : MeasurableSet V := measurableSet_orientedSpectralWindow b hB hT.compl
  have hE : MeasurableSet E := measurableSet_orientedSpectralWindow b hB MeasurableSet.univ
  have hUnion : U ∪ V = E := by
    ext p
    simp only [U, V, E, orientedSpectralWindow, barycenterRectangle, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true]
    tauto
  have hDis : Disjoint U V := disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.2 h₁.2.2
  have hEq := measure_union (μ := atoms x) hDis hV
  rw [hUnion, ← markedVagueCount_natCast_eq_atoms_of_spectralBound x hE hBb (fun _ h ↦ h.2.1),
    ← markedVagueCount_natCast_eq_atoms_of_spectralBound x hU hBb (fun _ h ↦ h.2.1),
    ← markedVagueCount_natCast_eq_atoms_of_spectralBound x hV hBb (fun _ h ↦ h.2.1)] at hEq
  rw [spectralWindowCount_eq_marked_univ x hB b]
  exact_mod_cast hEq

theorem map_cond_markedRectangleCount_eq_binomial (b : Bool)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hArea : 0 < volume.real B) {T : Set ℝ} (hT : MeasurableSet T) (m : ℕ) :
    (cond law {x | spectralWindowCount B x = m}).map
      (fun x ↦ markedVagueCount (orientedSpectralWindow b B T) (configuration x)) =
        binomial m (locationProbability T) := by
  let E := {x | spectralWindowCount B x = m}
  let F (x : State) := markedVagueCount (orientedSpectralWindow b B T) (configuration x)
  let a := (volume B).toNNReal
  have ha : 0 < a := by exact_mod_cast hArea
  have hE : MeasurableSet E := measurableSet_poissonSpectralCountEvent hB m
  have hEvent : law.real E = (poissonMeasure a).real {m} := real_spectralWindowCountEvent hB hBb m
  have hPos : 0 < law.real E := hEvent ▸ poissonMeasure_real_singleton_pos m ha
  have hNonzero : law E ≠ 0 := fun h ↦ hPos.ne' (by simp [measureReal_def, h])
  have : IsProbabilityMeasure (cond law E) := cond_isProbabilityMeasure hNonzero
  have hF : Measurable F := (measurable_markedVagueCount (measurableSet_orientedSpectralWindow b hB hT)).comp
    continuous_configuration.measurable
  have : IsProbabilityMeasure ((cond law E).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  apply ext_iff_measureReal_singleton.mpr
  intro k
  change ((cond law E).map F).real {k} = _
  rw [cond_map_real_apply law hE hF (measurableSet_singleton _), binomial_real_singleton]
  by_cases hk : k ≤ m
  · let V : Fin 2 → Set ℝ := ![T, Tᶜ]
    let D (i : Fin 2) : Set (ℂ × ℝ) := B ×ˢ V i
    let v : Fin 2 → ℕ := ![k, m - k]
    have hV (i : Fin 2) : MeasurableSet (V i) := by
      fin_cases i
      · exact hT
      · exact hT.compl
    have hD (i : Fin 2) : MeasurableSet (D i) := hB.prod (hV i)
    have hSub (i : Fin 2) : D i ⊆ B ×ˢ univ := fun _ hp ↦ ⟨hp.1, mem_univ _⟩
    have hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact disjoint_left.mpr fun _ hi hj ↦ hj.2 hi.2
      · exact disjoint_left.mpr fun _ hi hj ↦ hi.2 hj.2
      · exact (hij rfl).elim
    let Q (x : State) (i : Fin 2) := markedVagueCount ({b} ×ˢ D i) (configuration x)
    have hQ : Measurable Q := Measurable.of_eval fun i ↦
      (measurable_markedVagueCount ((measurableSet_singleton _).prod (hD i))).comp continuous_configuration.measurable
    have hPair : law.map Q = Measure.pi (fun i ↦ poissonMeasure (markedPairIntensity (D i)).toNNReal) :=
      orientedPairCountVectorLaw_eq_product (fun _ ↦ b) hD hB hBb hSub hDis
    have hPre : E ∩ F ⁻¹' {k} = Q ⁻¹' {v} := by
      ext x
      change (spectralWindowCount B x = m ∧ F x = k) ↔ Q x = v
      rw [spectralWindowCount_eq_add_markedCompl x b hB hBb hT, funext_iff, Fin.forall_fin_two]
      change (F x + markedVagueCount (orientedSpectralWindow b B Tᶜ) (configuration x) = m ∧ F x = k) ↔
        F x = k ∧ markedVagueCount (orientedSpectralWindow b B Tᶜ) (configuration x) = m - k
      omega
    let p (i : Fin 2) := (uniformBlockLocationLaw (V i)).toNNReal
    have hScale (i : Fin 2) : p i * a = (markedPairIntensity (D i)).toNNReal := by
      unfold p a markedPairIntensity D
      rw [Measure.prod_prod, ENNReal.toNNReal_mul, mul_comm]
    have hp₀ : (p 0 : ℝ) = (locationProbability T : ℝ) := rfl
    have hp : (∑ i, (p i : ℝ)) = 1 := by
      rw [Fin.sum_univ_two]
      change uniformBlockLocationLaw.real T + uniformBlockLocationLaw.real Tᶜ = 1
      rw [← measureReal_union disjoint_compl_right hT.compl (measure_ne_top _ _) (measure_ne_top _ _),
        union_compl_self]
      simp [measureReal_def]
    have hp₁ : (p 1 : ℝ) = 1 - (locationProbability T : ℝ) := by
      rw [Fin.sum_univ_two, hp₀] at hp
      linarith
    have hCard : (∑ i, v i) = m := by
      rw [Fin.sum_univ_two]
      change k + (m - k) = m
      omega
    rw [hPre, measureReal_def, ← Measure.map_apply hQ (measurableSet_singleton _), hPair, hEvent]
    change (poissonCountVectorLaw (fun i ↦ (markedPairIntensity (D i)).toNNReal)).real {v} /
      (poissonMeasure a).real {m} = _
    have hAlloc := conditional_multinomialAllocationWeight p hp ha v
    rw [hCard, show (fun i ↦ p i * a) = (fun i ↦ (markedPairIntensity (D i)).toNNReal) from funext hScale] at hAlloc
    rw [hAlloc, multinomialAllocationWeight, Fin.prod_univ_two, hp₀, hp₁]
    have hChoose : Nat.multinomial Finset.univ v = m.choose k := by
      rw [Nat.multinomial_univ_two, show k + (m - k) = m by omega,
        ← Nat.choose_mul_factorial_mul_factorial hk, mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    rw [hChoose]
    exact (mul_assoc _ _ _).symm
  · have hPre : E ∩ F ⁻¹' {k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      change spectralWindowCount B x = m ∧ F x = k at hx
      have h := spectralWindowCount_eq_add_markedCompl x b hB hBb hT
      change spectralWindowCount B x =
        F x + markedVagueCount (orientedSpectralWindow b B Tᶜ) (configuration x) at h
      omega
    rw [hPre, measureReal_empty, zero_div, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp

end NHBandPoisson.MarkedPoissonSample
