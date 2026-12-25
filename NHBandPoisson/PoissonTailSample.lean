module

public import NHBandPoisson.PoissonTailEigenpair

/-! Group the row costs at an actual eigenvalue into blocks. Transpose
keeps the ordered eigenvalue, so both costs can be integrated against
the same open spectral counting law. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeTranspose (p : OpenSpectralSample W n) : OpenSpectralSample W n := (p.1ᵀ,p.2)

theorem measurable_probeTranspose : Measurable (probeTranspose (W:=W) (n:=n)) :=
  (continuous_id.matrix_transpose.measurable.comp measurable_fst).prodMk measurable_snd

theorem probeTranspose_root (p : OpenSpectralSample W n) :
    orderedEigenvalues (probeTranspose p).1 (probeTranspose p).2 = orderedEigenvalues p.1 p.2 :=
  congrFun (orderedEigenvalues_eq_of_charpoly_eq (Matrix.charpoly_transpose p.1)) p.2

def probeSampleCost (p : OpenSpectralSample W n) : ℝ :=
  ∑ i,poissonSampleMark p i * probeTailCost i.1 (pinnedRowCandidate p.1 (orderedEigenvalues p.1 p.2) i)

def probeSampleDirection (p : OpenSpectralSample W n) : ℝ :=
  probeDirectionCost (orderedRightLine p.1 p.2)

def probeTailTest (i : Site W n) (p : ℂ × BandMatrix W n) :=
  probeTailCost i.1 (pinnedRowCandidate p.2 p.1 i)

theorem measurable_probeTailTest (i : Site W n) : Measurable (probeTailTest i) := by
  unfold probeTailTest
  simpa only [Function.comp_def,Prod.swap] using
    (measurable_probeTailCost (W:=W) i.1).comp ((measurable_pinnedRowCandidate_joint i).comp measurable_swap)

theorem measurable_probeSampleTest (i : Site W n) :
    Measurable (fun p : OpenSpectralSample W n ↦ probeTailTest i (orderedEigenvalues p.1 p.2,p.1)) := by
  have hm : Measurable (fun p : OpenSpectralSample W n ↦ orderedEigenvalues p.1 p.2) :=
    measurable_from_prod_countable_left (fun j ↦ measurable_orderedEigenvalues.eval (a:=j))
  exact (measurable_probeTailTest i).comp (hm.prodMk measurable_fst)

theorem measurable_probeSampleCost : Measurable (probeSampleCost (W:=W) (n:=n)) := by
  let f (i : Site W n) (p : OpenSpectralSample W n) :=
    poissonSampleMark p i * probeTailTest i (orderedEigenvalues p.1 p.2,p.1)
  have hf (i) : Measurable (f i) :=
    (measurable_poissonSampleMark i).mul (measurable_probeSampleTest i)
  exact Finset.measurable_fun_sum (f:=f) Finset.univ fun i _ ↦ hf i

theorem measurable_probeSampleDirection :
    Measurable (probeSampleDirection (W:=W) (n:=n)) :=
  measurable_from_prod_countable_left fun j ↦
    measurable_probeDirectionCost.comp (measurable_orderedRightLine j)

theorem probeSampleCost_nonneg (p : OpenSpectralSample W n) : 0 ≤ probeSampleCost p :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (poissonOpenMark_nonneg _ _ _) (probeTailCost_nonneg _ _)

theorem probeSampleCost_blocks (hW : 0<W) (p : OpenSpectralSample W n)
    {z : ℂ} (hz : orderedEigenvalues p.1 p.2 = z) (h : (z,p.1) ∈ boxSpectralRegularSet W n)
    {v u : BandVector W n} (hv : totalMass v = 1) (he : RightEigenpair p.1 z v)
    (hu : totalMass u = 1) (hf : RightEigenpair p.1ᵀ z u) :
    probeSampleCost p = ∑ k,probeBlockMark v u (probePairFactor v u) k * probeTailCost k v := by
  unfold probeSampleCost poissonSampleMark
  simp only [hz,probeTailCost_pin h hv he,Fintype.sum_prod_type,← Finset.sum_mul,
    poissonOpenMark_block_sum hW h hv he hu hf]

set_option maxHeartbeats 700000 in
theorem probeDiscarded_sum (hW : 0<W) (hn : W≤n) (p : OpenSpectralSample W n)
    (h : (orderedEigenvalues p.1 p.2,p.1) ∈ boxSpectralRegularSet W n)
    {B Γ : ℝ} (hB : 1≤B) (hΓ : 0<Γ) (hg : 1≤B*Γ) (hG : Γ≤B)
    (hΓ' : Γ = ∑ i,poissonSampleMark p i) :
    B * poissonDerivativeWeight p (probeTailThreshold B) ≤
      Γ * (probeSampleCost p + probeSampleCost (probeTranspose p) + probeSampleDirection (probeTranspose p)) := by
  let z := orderedEigenvalues p.1 p.2
  let A := p.1
  have ht := probeTail_regular_transpose h
  obtain ⟨v,hv,he,_⟩ := orderedRightLine_spec (A:=A) h.1 p.2
  have hspec : IsRightLineMark Aᵀ z (orderedRightLine Aᵀ p.2) := by
    rw [show z = orderedEigenvalues Aᵀ p.2 from (probeTranspose_root p).symm]
    exact orderedRightLine_spec ht.1 _
  obtain ⟨u,hu,hf,hP⟩ := hspec
  have he' : RightEigenpair Aᵀᵀ z v := by rw [Matrix.transpose_transpose]; exact he
  have hv' := probeTail_pos hW h hv he
  have hu' := probeTail_pos hW ht hu hf
  have hdir : probeSampleDirection (probeTranspose p) = probeDirectionCost (lineProjector u) :=
    congrArg probeDirectionCost hP
  have hmass : Γ = ∑ k, probeBlockMark v u (probePairFactor v u) k := by
    rw [hΓ',Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ poissonOpenMark_block_sum hW h hv he hu hf k
  rw [probeSampleCost_blocks hW p rfl h hv he hu hf,
    probeSampleCost_blocks hW (probeTranspose p) (probeTranspose_root p) ht hu hf hv he',
    probePairFactor_comm u v,hdir,probeDirectionCost_eq,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,poissonDerivativeWeight,Fintype.sum_prod_type,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  refine probeDiscarded_block hW hn k hv' hu' hB (probePairFactor_nonneg _ _) hΓ hg hG hmass
    (fun i ↦ poissonSampleMark p (k,i)) (fun _ ↦ poissonOpenMark_nonneg _ _ _)
    (poissonOpenMark_block_sum hW h hv he hu hf k) ?_
  intro i
  rw [poissonSampleMark,poissonOpenMark_eq_pair hW h hv he hu hf,probeBlockMark]
  dsimp only
  field_simp [(hu' k).ne']

end NHBandPoisson

