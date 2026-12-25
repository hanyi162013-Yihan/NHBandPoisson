module

public import NHBandPoisson.CrossoverCubicHybridLeadingReadout
public import NHBandPoisson.CrossoverAdjacentGaussianCovariance

/-! A cubic monomial has a single cyclic readout on the driver space.
Permutation of the three factors and extension to higher ranks preserve it. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "C[" k "]" => Fin 2 × GinibreHermitianComponent k
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def crossoverFrameAdjacentSitePerm (L : ℕ) (a : Fin 2) : Equiv.Perm (Fin L) :=
  if a = 0 then Equiv.refl _ else (finRotate L).symm

theorem crossoverFrameAdjacentSitePerm_apply {L : ℕ} (a : Fin 2) (i : Fin L) :
    crossoverFrameAdjacentSitePerm L a i = crossoverFrameAdjacentSite i a := by
  unfold crossoverFrameAdjacentSitePerm crossoverFrameAdjacentSite
  split_ifs <;> rfl

def crossoverDriverCubicMonomialSum {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (a : Fin 3 → C[r]) (p : P[n,r]) : ℂ :=
  ∑ i, ∏ d, crossoverStandardizedDriverHybridComponent K s cutoff p
    (crossoverFrameAdjacentSitePerm (n + 1) (a d).1 i) (a d).2

def crossoverDriverCubicMonomialSwitch {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (a : Fin 3 → C[r]) (p : P[n,r]) : ℂ :=
  (crossoverDriverCubicMonomialSum K s (cutoff + 1) a p -
    crossoverDriverCubicMonomialSum K s cutoff a p) / (s : ℂ)

theorem crossoverDriverCubicMonomialSum_perm {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (a : Fin 3 → C[r]) (σ : Equiv.Perm (Fin 3)) (p : P[n,r]) :
    crossoverDriverCubicMonomialSum K s cutoff (a ∘ σ) p = crossoverDriverCubicMonomialSum K s cutoff a p := by
  unfold crossoverDriverCubicMonomialSum
  exact Finset.sum_congr rfl fun i _ ↦
    Equiv.prod_comp σ (fun d ↦ crossoverStandardizedDriverHybridComponent K s cutoff p
      (crossoverFrameAdjacentSitePerm (n + 1) (a d).1 i) (a d).2)

theorem crossoverDriverCubicMonomialSwitch_perm {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (a : Fin 3 → C[r]) (σ : Equiv.Perm (Fin 3)) (p : P[n,r]) :
    crossoverDriverCubicMonomialSwitch K s cutoff (a ∘ σ) p = crossoverDriverCubicMonomialSwitch K s cutoff a p := by
  unfold crossoverDriverCubicMonomialSwitch
  rw [crossoverDriverCubicMonomialSum_perm, crossoverDriverCubicMonomialSum_perm]

def crossoverLiftCubicMonomial {r : ℕ} (a : Fin 3 → C[r]) (m : ℕ) : Fin 3 → C[r+m] :=
  fun d ↦ ((a d).1, crossoverFrameLiftComplexComponent (a d).2 m)

theorem crossoverDriverCubicMonomialSum_lift {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (a : Fin 3 → C[r]) (m : ℕ) (p : P[n,r+m]) :
    crossoverDriverCubicMonomialSum K s cutoff (crossoverLiftCubicMonomial a m) p =
      crossoverDriverCubicMonomialSum K s cutoff a (crossoverHierarchicalFrameDriverPrefix n r m p) := by
  unfold crossoverDriverCubicMonomialSum crossoverLiftCubicMonomial
  refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun d _ ↦ ?_
  exact crossoverStandardizedDriverHybridComponent_lift K s cutoff
    (crossoverFrameAdjacentSitePerm (n + 1) (a d).1 i) (a d).2 m p

theorem crossoverDriverCubicMonomialSwitch_lift {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ)
    (a : Fin 3 → C[r]) (m : ℕ) (p : P[n,r+m]) :
    crossoverDriverCubicMonomialSwitch K s cutoff (crossoverLiftCubicMonomial a m) p =
      crossoverDriverCubicMonomialSwitch K s cutoff a (crossoverHierarchicalFrameDriverPrefix n r m p) := by
  unfold crossoverDriverCubicMonomialSwitch
  rw [crossoverDriverCubicMonomialSum_lift, crossoverDriverCubicMonomialSum_lift]

theorem measurable_crossoverFrameCubicShearHybrid (r cutoff : ℕ) :
    Measurable (fun p : X[r] × X[r] ↦ crossoverFrameCubicShearHybrid cutoff p.1 p.2) := by
  apply measurable_fst.fst.prodMk
  apply Measurable.of_eval
  intro a
  change Measurable (fun p : X[r] × X[r] ↦ if a.2.val.val < cutoff then p.1.2 a else p.2.2 a)
  have h₁ : Measurable (fun p : X[r] × X[r] ↦ p.1.2 a) := (measurable_pi_apply a).comp measurable_fst.snd
  have h₂ : Measurable (fun p : X[r] × X[r] ↦ p.2.2 a) := (measurable_pi_apply a).comp measurable_snd.snd
  by_cases h : a.2.val.val < cutoff
  · simp only [ite_eq_left h]
    exact h₁
  · simp only [ite_eq_right h]
    exact h₂

theorem measurable_crossoverStandardizedDriverHybridComponent {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ) (i : Fin (n + 1))
    (a : GinibreHermitianComponent r) :
    Measurable (fun p : P[n,r] ↦ crossoverStandardizedDriverHybridComponent K s cutoff p i a) := by
  let T := crossoverHierarchicalFrameDriverReadout K r
  have hT : Measurable T := measurable_crossoverHierarchicalFrameDriverReadout K r
  have hx : Measurable (fun p : P[n,r] ↦ ginibreFrameCloseCoordinates (T p).1 i) :=
    (measurable_pi_apply i).comp (measurable_ginibreFrameCloseCoordinates.comp (measurable_fst.comp hT))
  have hy : Measurable (fun p : P[n,r] ↦ (T p).2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp hT)
  exact ((measurable_crossoverFrameComplexComponent a).comp
    ((measurable_crossoverFrameCubicShearHybrid r cutoff).comp (hx.prodMk hy))).const_mul _

theorem measurable_crossoverDriverCubicMonomialSwitch {n r : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ) (cutoff : ℕ) (a : Fin 3 → C[r]) :
    Measurable (crossoverDriverCubicMonomialSwitch K s cutoff a) := by
  have h (j : ℕ) : Measurable (crossoverDriverCubicMonomialSum K s j a) :=
    Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_prod _ fun d _ ↦
      measurable_crossoverStandardizedDriverHybridComponent K s j
        (crossoverFrameAdjacentSitePerm (n + 1) (a d).1 i) (a d).2
  exact ((h _).sub (h _)).div_const _

theorem tendsto_measure_crossoverDriverCubicMonomialSwitch_lift
    (r m cutoff : ℕ) (n : ℕ → ℕ) (q W s : ℕ → ℝ) (a : Fin 3 → C[r]) {ε : ℝ}
    (hL : Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) r {p |
      ε ≤ ‖crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
        (s i) cutoff a p‖}) atTop (𝓝 0)) :
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (r + m) {p |
      ε ≤ ‖crossoverDriverCubicMonomialSwitch (ginibreCyclicComplexRowCovariance (n i) (q i) (W i))
        (s i) cutoff (crossoverLiftCubicMonomial a m) p‖}) atTop (𝓝 0) := by
  refine hL.congr' (Eventually.of_forall fun i ↦ ?_)
  let K := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
  let E := crossoverDriverCubicMonomialSwitch K (s i) cutoff a
  have hE : Measurable E := measurable_crossoverDriverCubicMonomialSwitch K _ _ _
  have hA : MeasurableSet {p | ε ≤ ‖E p‖} := measurableSet_le measurable_const hE.norm
  have hP := measurePreserving_crossoverHierarchicalFrameDriverPrefix (n i) r (q i) (W i) m
  have hEq := (hP.measure_preimage hA.nullMeasurableSet).symm
  simp_rw [crossoverDriverCubicMonomialSwitch_lift]
  exact hEq

end NHBandPoisson
