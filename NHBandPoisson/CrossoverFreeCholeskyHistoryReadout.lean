module

public import NHBandPoisson.CrossoverFreeCholeskyHistoryKernel
public import NHBandPoisson.CrossoverCholeskyIndependentDiagPaths

/-! The diagonal histories read from a sample of the conditional
kernel agree almost surely with its specified input. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "Z[" k "]" => (X[k]×P)

def crossoverCholeskyStateHistories (k : ℕ) (x : X[k]) : H[k] :=
  crossoverCholeskyLogHistories k x.1

theorem measurable_crossoverCholeskyStateHistories (k : ℕ) :
    Measurable (crossoverCholeskyStateHistories k) :=
  (continuous_crossoverCholeskyLogHistories k).measurable.comp measurable_fst

theorem map_crossoverFreeCholeskyRowKernel_histories (k : ℕ) {T : ℝ} (hT : 0<T) (x : Z[k]) :
    (crossoverFreeCholeskyRowKernel k hT x).map (crossoverCholeskyStateHistories (k+1))=
      Measure.dirac (Fin.snoc (α:=fun _ ↦ P) (crossoverCholeskyStateHistories k x.1) x.2) := by
  let F (u : V[k]) := crossoverQuadraticStateExtend k (x,u)
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_const.prodMk measurable_id)
  rw [crossoverFreeCholeskyRowKernel_apply]
  change Measure.map _ (Measure.map F _)=_
  rw [Measure.map_map (measurable_crossoverCholeskyStateHistories _) hF]
  have hComp : crossoverCholeskyStateHistories (k+1) ∘ F=
      fun _ ↦ Fin.snoc (α:=fun _ ↦ P) (crossoverCholeskyStateHistories k x.1) x.2 := by
    funext u
    exact crossoverCholeskyLogHistories_append x.1.1 x.2
  rw [hComp,Measure.map_const,measure_univ,one_smul]

theorem map_crossoverFreeCholeskyHistoryKernel_histories {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    (crossoverFreeCholeskyHistoryKernel hT k p).map (crossoverCholeskyStateHistories (k+1))=
      Measure.dirac p := by
  induction k with
  | zero =>
    simp only [crossoverFreeCholeskyHistoryKernel,Kernel.deterministic_apply]
    rw [Measure.map_dirac' (measurable_crossoverCholeskyStateHistories _)]
    congr 1
    funext i
    have hi : i=0 := by
      apply Fin.ext
      have h := i.isLt
      change i.val=0
      omega
    rw [hi]
    rfl
  | succ k ih =>
    let ν := crossoverFreeCholeskyHistoryKernel hT k (fun i ↦ p i.castSucc)
    let b := p (Fin.last (k+1))
    let J : X[k+1]→H[k+1] := crossoverCholeskyStateHistories (k+1)
    let F (p : H[k+1]×P) := Fin.snoc (α:=fun _ ↦ P) p.1 p.2
    have hJ := measurable_crossoverCholeskyStateHistories (k+1)
    have hF : Measurable F := by
      apply measurable_pi_iff.mpr
      intro i
      induction i using Fin.lastCases with
      | last => simpa only [F,Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : H[k+1]×P→P))
      | cast i =>
        simp only [F,Fin.snoc_castSucc]
        change Measurable ((fun f : H[k+1] ↦ f i) ∘ Prod.fst)
        exact (measurable_pi_apply i).comp measurable_fst
    rw [crossoverFreeCholeskyHistoryKernel_succ,Measure.map_bind
      (crossoverFreeCholeskyRowKernel (k+1) hT).measurable.aemeasurable
      (measurable_crossoverCholeskyStateHistories _).aemeasurable]
    simp_rw [map_crossoverFreeCholeskyRowKernel_histories]
    change (ν.prod (Measure.dirac b)).bind (fun x ↦ Measure.dirac ((F ∘ Prod.map J id) x))=_
    rw [Measure.bind_dirac_eq_map _ (hF.comp (hJ.prodMap measurable_id)),
      ← Measure.map_map hF (hJ.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hJ measurable_id,Measure.map_id]
    change Measure.map F ((ν.map J).prod (Measure.dirac b))=_
    rw [show ν.map J=Measure.dirac (fun i : Fin (k+1) ↦ p i.castSucc) from ih _,
      Measure.dirac_prod_dirac,Measure.map_dirac' hF]
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => simp [F,b]
    | cast i => simp [F]

theorem ae_crossoverFreeCholeskyHistoryKernel_histories {T : ℝ} (hT : 0<T) (k : ℕ) (p : H[k+1]) :
    ∀ᵐ x ∂crossoverFreeCholeskyHistoryKernel hT k p,crossoverCholeskyStateHistories (k+1) x=p := by
  have hs : MeasurableSet {q : H[k+1] | q=p} := measurableSet_singleton p
  apply (ae_map_iff (measurable_crossoverCholeskyStateHistories (k+1)).aemeasurable hs).mp
  rw [map_crossoverFreeCholeskyHistoryKernel_histories,ae_dirac_iff hs]

end NHBandPoisson
