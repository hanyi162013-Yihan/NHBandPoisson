module

public import NHBandPoisson.CrossoverWeightedCholeskyHistoryKernel
public import NHBandPoisson.CrossoverFreeCholeskyHistoryReadout

/-! Shear conditioning and return weighting preserve the given log
diagonal histories at every step of the cyclic recursion. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "H[" k "]" => (Fin k→P)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "Z[" k "]" => (X[k]×P)

theorem ae_crossoverWeightedCholeskyRowKernel_histories (k : ℕ) (hk : 0<k) {T : ℝ}
    (hT : 0<T) (x : Z[k]) :
    ∀ᵐ f ∂crossoverWeightedCholeskyRowKernel k hk hT x,
      crossoverCholeskyStateHistories (k+1) f=
        Fin.snoc (α:=fun _ ↦ P) (crossoverCholeskyStateHistories k x.1) x.2 := by
  let h := Fin.snoc (α:=fun _ ↦ P) (crossoverCholeskyStateHistories k x.1) x.2
  let F (z : V[k]) := crossoverQuadraticStateExtend k (x,z)
  have hF : Measurable F := (continuous_crossoverQuadraticStateExtend k).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hs : MeasurableSet {y : X[k+1] | crossoverCholeskyStateHistories (k+1) y=h} :=
    measurableSet_eq_fun (measurable_crossoverCholeskyStateHistories _) measurable_const
  rw [crossoverWeightedCholeskyRowKernel_apply,crossoverPinnedCholeskyRowKernel_apply]
  apply Measure.ae_smul_measure
  apply (ae_map_iff hF.aemeasurable hs).mpr
  exact ae_of_all _ fun z ↦ crossoverCholeskyLogHistories_append x.1.1 x.2

theorem ae_crossoverWeightedCholeskyHistoryKernel_histories {T : ℝ} (hT : 0<T) (k : ℕ)
    (p : H[k+1]) :
    ∀ᵐ f ∂crossoverWeightedCholeskyHistoryKernel hT k p,
      crossoverCholeskyStateHistories (k+1) f=p := by
  induction k with
  | zero => exact ae_crossoverFreeCholeskyHistoryKernel_histories hT 0 p
  | succ k ih =>
    let a (i : Fin (k+1)) := p i.castSucc
    let v := p (Fin.last (k+1))
    let μ := crossoverWeightedCholeskyHistoryKernel hT k a
    let K := crossoverWeightedCholeskyRowKernel (k+1) (Nat.succ_pos k) hT
    have hs : MeasurableSet {y : X[k+2] | ¬crossoverCholeskyStateHistories (k+2) y=p} :=
      (measurableSet_eq_fun (measurable_crossoverCholeskyStateHistories _) measurable_const).compl
    have hPairs : ∀ᵐ x ∂μ.prod (Measure.dirac v),
        crossoverCholeskyStateHistories (k+1) x.1=a ∧ x.2=v := by
      have hM : MeasurableSet {x : Z[k+1] | crossoverCholeskyStateHistories (k+1) x.1=a ∧ x.2=v} :=
        (measurableSet_eq_fun
          ((measurable_crossoverCholeskyStateHistories _).comp measurable_fst) measurable_const).inter
            (measurableSet_eq_fun measurable_snd measurable_const)
      apply (Measure.ae_prod_iff_ae_ae hM).mpr
      filter_upwards [ih a] with x hx
      have hDir : ∀ᵐ y ∂Measure.dirac v,y=v := (ae_dirac_iff (measurableSet_singleton v)).mpr rfl
      exact hDir.mono (fun _ hy ↦ ⟨hx,hy⟩)
    rw [crossoverWeightedCholeskyHistoryKernel_succ]
    change ∀ᵐ f ∂(μ.prod (Measure.dirac v)).bind K,crossoverCholeskyStateHistories (k+2) f=p
    rw [ae_iff,Measure.bind_apply hs K.measurable.aemeasurable]
    apply lintegral_eq_zero_iff' (K.measurable_coe hs).aemeasurable |>.mpr
    filter_upwards [hPairs] with x hx
    change K x {f | ¬crossoverCholeskyStateHistories (k+2) f=p}=0
    apply ae_iff.mp
    filter_upwards [ae_crossoverWeightedCholeskyRowKernel_histories (k+1) (Nat.succ_pos k) hT x] with f hf
    rw [hf,hx.1,hx.2]
    funext i
    induction i using Fin.lastCases with
    | last => simp [v]
    | cast i => simp [a]

end NHBandPoisson
