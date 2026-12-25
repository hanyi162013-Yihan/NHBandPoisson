module

public import NHBandPoisson.PoissonCountVariance
public import NHBandPoisson.PoissonOrderedArrivalLaw
public import NHBandPoisson.PlanarPoissonBorelWindowCounts

/-! Overlapping Poisson counts have covariance equal to the area of
their shared region. The formula applies to arbitrary bounded Borel windows. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem borelWindowCount_union_of_disjoint {A B : Set ℂ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) (hDis : Disjoint A B) (x : State) :
    borelWindowCount (A ∪ B) x = borelWindowCount A x + borelWindowCount B x := by
  have h := measure_union hDis hB (μ := atoms x)
  rw [atoms_apply_eq_borelWindowCount (hA.union hB) (hAb.union hBb),
    atoms_apply_eq_borelWindowCount hA hAb, atoms_apply_eq_borelWindowCount hB hBb, ← Nat.cast_add] at h
  exact_mod_cast h

theorem memLp_borelWindowCount {A : Set ℂ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    MemLp (fun x ↦ (borelWindowCount A x : ℝ)) 2 law := by
  have h := memLp_poissonCount (volume A).toNNReal
  rw [← map_law_borelWindowCount hA hAb] at h
  exact h.comp_of_map (measurable_borelWindowCount hA).aemeasurable

theorem variance_borelWindowCount {A : Set ℂ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Var[(fun x ↦ (borelWindowCount A x : ℝ)); law] = volume.real A := by
  have hF : Measurable (fun n : ℕ ↦ (n : ℝ)) := Measurable.of_discrete
  rw [← covariance_self (memLp_borelWindowCount hA hAb).aemeasurable,
    ← covariance_map_fun hF.aestronglyMeasurable hF.aestronglyMeasurable (measurable_borelWindowCount hA).aemeasurable,
    map_law_borelWindowCount hA hAb, covariance_self hF.aemeasurable, variance_poissonCount]
  rfl

theorem iIndepFun_borelWindowCount_of_disjoint {I : Type*} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i ≠ j → volume (B i ∩ B j) = 0) :
    iIndepFun (fun i x ↦ borelWindowCount (B i) x) law := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_borelWindowCount (hB i)).aemeasurable)).mpr
  simp_rw [map_law_borelWindowCount (hB _) (hBb _)]
  exact borelWindowCountVectorLaw_eq_product hB hBb hDis

theorem covariance_borelWindowCount {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    cov[(fun x ↦ (borelWindowCount A x : ℝ)), (fun x ↦ (borelWindowCount B x : ℝ)); law] =
      volume.real (A ∩ B) := by
  let D : Fin 3 → Set ℂ := ![A \ B, A ∩ B, B \ A]
  have hD (i : Fin 3) : MeasurableSet (D i) := by
    fin_cases i
    · exact hA.diff hB
    · exact hA.inter hB
    · exact hB.diff hA
  have hDb (i : Fin 3) : Bornology.IsBounded (D i) := by
    fin_cases i
    · exact hAb.subset diff_subset
    · exact hAb.subset inter_subset_left
    · exact hBb.subset diff_subset
  have hDis (i j : Fin 3) (hij : i ≠ j) : Disjoint (D i) (D j) := by
    fin_cases i <;> fin_cases j <;> (try contradiction)
    all_goals
      rw [Set.disjoint_left]
      intro x hx hy
      simp [D] at hx hy
      tauto
  let X (i : Fin 3) (x : State) := (borelWindowCount (D i) x : ℝ)
  have hLp i : MemLp (X i) 2 law := memLp_borelWindowCount (hD i) (hDb i)
  have hInd := iIndepFun_borelWindowCount_of_disjoint hD hDb
    (fun i j hij ↦ by rw [(hDis i j hij).inter_eq, measure_empty])
  have hZero (i j : Fin 3) (hij : i ≠ j) : cov[X i, X j; law] = 0 :=
    ((hInd.indepFun hij).comp (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ)))
      Measurable.of_discrete).covariance_eq_zero (hLp i) (hLp j)
  have hDA : D 0 ∪ D 1 = A := by
    change (A \ B) ∪ (A ∩ B) = A
    ext w
    simp only [mem_union, mem_diff, mem_inter_iff]
    tauto
  have hDB : D 1 ∪ D 2 = B := by
    change (A ∩ B) ∪ (B \ A) = B
    ext w
    simp only [mem_union, mem_diff, mem_inter_iff]
    tauto
  have hXA : (fun x ↦ (borelWindowCount A x : ℝ)) = X 0 + X 1 := by
    funext x
    have h := borelWindowCount_union_of_disjoint (hD 0) (hD 1) (hDb 0) (hDb 1) (hDis 0 1 (by decide)) x
    rw [hDA] at h
    change (borelWindowCount A x : ℝ) = (borelWindowCount (D 0) x : ℝ) + (borelWindowCount (D 1) x : ℝ)
    exact_mod_cast h
  have hXB : (fun x ↦ (borelWindowCount B x : ℝ)) = X 1 + X 2 := by
    funext x
    have h := borelWindowCount_union_of_disjoint (hD 1) (hD 2) (hDb 1) (hDb 2) (hDis 1 2 (by decide)) x
    rw [hDB] at h
    change (borelWindowCount B x : ℝ) = (borelWindowCount (D 1) x : ℝ) + (borelWindowCount (D 2) x : ℝ)
    exact_mod_cast h
  rw [hXA, hXB, covariance_add_left (hLp 0) (hLp 1) ((hLp 1).add (hLp 2)),
    covariance_add_right (hLp 0) (hLp 1) (hLp 2), covariance_add_right (hLp 1) (hLp 1) (hLp 2),
    hZero 0 1 (by decide), hZero 0 2 (by decide), hZero 1 2 (by decide), covariance_self (hLp 1).aemeasurable]
  simp only [add_zero, zero_add]
  change Var[(fun x ↦ (borelWindowCount (A ∩ B) x : ℝ)); law] = volume.real (A ∩ B)
  exact variance_borelWindowCount (hA.inter hB) (hAb.subset inter_subset_left)

end NHBandPoisson.PlanarPoissonSample
