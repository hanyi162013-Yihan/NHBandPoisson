module

public import NHBandPoisson.IndependentProportionalPoissonLaws
public import NHBandPoisson.OpenChainPoissonLimit
public import NHBandPoisson.PathPartitionIntervals

/-! The actual independent path restrictions have Poisson limits on the
same unfolding as the parent matrix. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def independentOpenLeafSpectraLaw (W : ℕ) (L : I → ℕ) (s : ℝ) (z : ℂ) :
    ProbabilityMeasure (I → PlanarVagueMeasure) :=
  independentPlanarLaws (fun i ↦ scaledBandSpectralPointProcessLaw (openMatrixLaw W (L i)) s z)

theorem tendsto_independentOpenLeafSpectraLaw
    (hOpen : OpenChainPoissonLimit bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (L' : ℕ → I → ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hL' : ∀ n i,4≤L' n i) (hLe : ∀ n i,L' n i≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (p : I → Ioi (0:ℝ)) (hP : ∀ i,Tendsto (fun n ↦ (L' n i:ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ)))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ independentOpenLeafSpectraLaw (W n) (L' n)
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n))
      atTop (𝓝 (independentProportionalPlanarPoissonLaw p)) := by
  apply tendsto_independentPlanarLaws_of_tendsto _ _ (independentProportionalPlanarPoissonLaw_innerRegular p)
  intro i
  let T (n : ℕ) := L' n i
  let N (n : ℕ) := W n*L n
  let M (n : ℕ) := W n*T n
  have hW₀ n : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hN₀ n : 0<N n := Nat.mul_pos (hW₀ n) ((by decide : 0<4).trans_le (hL n))
  have hM₀ n : 0<M n := Nat.mul_pos (hW₀ n) ((by decide : 0<4).trans_le (hL' n i))
  have hMN n : M n≤N n := Nat.mul_le_mul_left _ (hLe n i)
  have hRatio : Tendsto (fun n ↦ (M n:ℝ)/(N n:ℝ)) atTop (𝓝 (p i:ℝ)) := by
    refine (hP i).congr' (Eventually.of_forall fun n ↦ ?_)
    have hWr : (W n:ℝ)≠0 := by exact_mod_cast (hW₀ n).ne'
    change (T n:ℝ)/(L n:ℝ)=((W n*T n:ℕ):ℝ)/((W n*L n:ℕ):ℝ)
    push_cast
    rw [mul_div_mul_left _ _ hWr]
  have hMAtTop := tendsto_size_atTop_of_proportion (p i).property hN hRatio
  have hScaleM := tendsto_poissonBandwidthRatio_of_proportion (p i).property hN hScale hMN hRatio
  exact tendsto_scaledBandSpectrum_of_proportion openMatrixLaw W T N hN₀ hM₀
    (fun n ↦ bulkMeanDensityLimit (W n) (z n)) z hRatio
    ((hOpen δ hδ hδ' W T hW (fun n ↦ hL' n i) hMAtTop hScaleM).2 z hz)

end NHBandPoisson
