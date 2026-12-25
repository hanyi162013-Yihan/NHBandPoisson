module

public import NHBandPoisson.CrossoverConeHeatKernelContinuityTV

/-! The confluent analytic chamber row agrees with the cone heat law
for every positive-definite starting matrix, including repeated eigenvalues. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

private theorem crossoverConeDiagonalState_charpoly_perm {k : ℕ} (x : V[k])
    (σ : Equiv.Perm (Fin k)) :
    (crossoverConeDiagonalState (x ∘ σ)).val.charpoly = (crossoverConeDiagonalState x).val.charpoly := by
  change (Matrix.diagonal (fun i ↦ (Real.exp (x (σ i)) : ℂ))).charpoly =
    (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))).charpoly
  rw [Matrix.charpoly_diagonal,Matrix.charpoly_diagonal]
  exact Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (Real.exp (x i) : ℂ))

private theorem crossoverConeFactorCongruence_unitary_charpoly {k : ℕ} (Q : M[k])
    (u : ComplexUnitary (Fin k)) :
    (crossoverConeFactorCongruence u.val Q).charpoly = Q.charpoly := by
  change ((u.val*Q)*u.valᴴ).charpoly = Q.charpoly
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self,Matrix.one_mul]

set_option maxHeartbeats 4800000 in
theorem crossoverFreeWeylConeChamberKernel_eq_confluent {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) :
    crossoverFreeWeylConeChamberKernel k T P =
      crossoverConeWeylChamberConfluentKernel k T (crossoverConeSortedLogSpectrum P.val) := by
  obtain ⟨u,x,hx⟩ := exists_ginibreHaarSpectralPath_one P.val P.property
  have hP : crossoverConeFactorCongruence u.val (crossoverConeDiagonalState x).val = P.val := by
    rw [← hx,ginibreHaarSpectralPath_eq_mul]
    change (u.val*Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ)))*u.valᴴ = _
    simp only [one_mul,Complex.ofReal_exp]
  let σ := Tuple.sort x
  let z := x ∘ σ
  have hz : Monotone z := Tuple.monotone_sort x
  let e (n : ℕ) : ℝ := 1/(n+1)
  let y (n : ℕ) (i : Fin (k+1)) := z i + e n*(i.val:ℝ)
  have hy (n : ℕ) : StrictMono (y n) := by
    intro i j hij
    have he : 0<e n := by unfold e; positivity
    have hcast : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast (Fin.lt_def.mp hij)
    exact add_lt_add_of_le_of_lt (hz hij.le) (mul_lt_mul_of_pos_left hcast he)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hyLim : Tendsto y atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [zero_mul,add_zero] using (tendsto_const_nhds (x := z i)).add (he.mul_const (i.val:ℝ))
  let F (w : V[k+1]) : P[k+1] :=
    ⟨crossoverConeFactorCongruence u.val (crossoverConeDiagonalState (w ∘ σ.symm)).val, by
      change ((u.val*(crossoverConeDiagonalState (w ∘ σ.symm)).val)*star u.val).PosDef
      exact (Unitary.isUnit_coe.posDef_star_right_conjugate_iff).mpr
        (crossoverConeDiagonalState (w ∘ σ.symm)).property⟩
  have hF : Continuous F := by
    have hInd : Topology.IsInducing (Subtype.val : P[k+1] → M[k+1]) := .subtypeVal
    apply hInd.continuous_iff.mpr
    let f (w : V[k+1]) := w ∘ σ.symm
    have hf : Continuous f := continuous_pi fun i ↦ continuous_apply (σ.symm i)
    change Continuous ((crossoverConeFactorCongruence u.val : M[k+1] → M[k+1]) ∘
      (Subtype.val : P[k+1] → M[k+1]) ∘ crossoverConeDiagonalState ∘ f)
    exact (crossoverConeFactorCongruence u.val).continuous.comp
      (continuous_subtype_val.comp ((continuous_crossoverConeDiagonalState (k+1)).comp hf))
  have hFz : F z = P := by
    apply Subtype.ext
    change crossoverConeFactorCongruence u.val (crossoverConeDiagonalState (z ∘ σ.symm)).val = P.val
    have hEq : z ∘ σ.symm = x := by
      funext i
      simp only [z,Function.comp_apply,Equiv.apply_symm_apply]
    rw [hEq,hP]
  have hVal (n : ℕ) : crossoverConeSortedLogSpectrum (F (y n)).val = y n := by
    have hChar : (F (y n)).val.charpoly = (crossoverConeDiagonalState (y n)).val.charpoly := by
      change (crossoverConeFactorCongruence u.val
        (crossoverConeDiagonalState (y n ∘ σ.symm)).val).charpoly = _
      rw [crossoverConeFactorCongruence_unitary_charpoly,crossoverConeDiagonalState_charpoly_perm]
    change (fun i ↦ (((F (y n)).val.charpoly.roots.map (fun v ↦ Real.log v.re)).sort (· ≤ ·)).getD i.val 0) = y n
    rw [hChar]
    exact crossoverConeSortedLogSpectrum_diagonal (hy n)
  let p (n : ℕ) := F (y n)
  have hp : Tendsto p atTop (𝓝 P) := by
    rw [← hFz]
    exact (hF.tendsto z).comp hyLim
  have hz' : crossoverConeSortedLogSpectrum P.val = z := by
    have hp' := ((continuous_crossoverConeSortedLogSpectrum (k+1)).tendsto P).comp hp
    have hSeq : (fun n ↦ crossoverConeSortedLogSpectrum (p n).val) = y := funext hVal
    change Tendsto (fun n ↦ crossoverConeSortedLogSpectrum (p n).val) atTop
      (𝓝 (crossoverConeSortedLogSpectrum P.val)) at hp'
    rw [hSeq] at hp'
    exact tendsto_nhds_unique hp' hyLim
  rw [hz']
  let a (n : ℕ) : Y[k+1] := ⟨y n,hy n⟩
  let μ (n : ℕ) := crossoverFreeWeylConeChamberKernel k T (p n)
  let ν := crossoverFreeWeylConeChamberKernel k T P
  let ρ := crossoverConeWeylChamberConfluentKernel k T z
  have hμ (n : ℕ) : μ n = crossoverConeWeylChamberKernel (k+1) T (a n) := by
    have hStrict : StrictMono (crossoverConeSortedLogSpectrum (p n).val) := (hVal n) ▸ hy n
    unfold μ
    rw [crossoverFreeWeylConeChamberKernel_eq_heat_of_strictLogSpectrum hT k (p n) hStrict]
    congr 1
    apply Subtype.ext
    exact (crossoverConeChamberReadout_val hStrict).trans (hVal n)
  have hν : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0) :=
    tendsto_tvDist_crossoverFreeWeylConeChamberKernel hT k p P hp
  have hρ : Tendsto (fun n ↦ tvDist (μ n) ρ) atTop (𝓝 0) := by
    simpa only [hμ] using tendsto_tvDist_crossoverConeWeylChamberKernel_confluent hT k a z hyLim
  have hSum : Tendsto (fun n ↦ tvDist (μ n) ν + tvDist (μ n) ρ) atTop (𝓝 0) := by
    simpa only [add_zero] using hν.add hρ
  have hProb (Q : P[k+1]) : IsProbabilityMeasure (crossoverFreeWeylConeChamberKernel k T Q) := by
    rw [← map_crossoverFreeWeylConeKernel_positiveChamberReadout]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_crossoverConePositiveChamberReadout k).aemeasurable).mpr inferInstance
  have hLe : tvDist ν ρ ≤ 0 := ge_of_tendsto hSum (Eventually.of_forall fun n ↦ by
    have hFin : IsProbabilityMeasure (μ n) := hProb (p n)
    rw [tvDist_comm (μ n) ν]
    exact tvDist_triangle ν (μ n) ρ)
  have hνProb : IsProbabilityMeasure ν := hProb P
  have hρProb : IsProbabilityMeasure ρ := inferInstance
  exact tvDist_eq_zero_iff.mp (le_antisymm hLe tvDist_nonneg)

end NHBandPoisson
