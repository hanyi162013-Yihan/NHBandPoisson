module

public import NHBandPoisson.CrossoverArcVaryingWeakTests
public import NHBandPoisson.CrossoverShearWeightMesh

/-! Weak path convergence gives high-probability bounded-height
charts with small adjacent mesh increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcPathMeshIncrement (n : ℕ) (f : P) (i : Fin (n+1)) : ℝ :=
  f (crossoverGridEndpoint n i.succ)-f (crossoverGridEndpoint n i.castSucc)

def crossoverArcReferencePathChart (n : ℕ) (B ρ : ℝ) : Set (P×P) :=
  {x | ‖x‖≤B ∧ ∀ i : Fin (n+1),
    |crossoverArcPathMeshIncrement n x.1 i|+|crossoverArcPathMeshIncrement n x.2 i|≤ρ}

theorem isClosed_crossoverArcReferencePathChart (n : ℕ) (B ρ : ℝ) :
    IsClosed (crossoverArcReferencePathChart n B ρ) := by
  have hInc (i : Fin (n+1)) : Continuous (fun f : P ↦ crossoverArcPathMeshIncrement n f i) :=
    (continuous_eval_const (crossoverGridEndpoint n i.succ)).sub
      (continuous_eval_const (crossoverGridEndpoint n i.castSucc))
  have h (i : Fin (n+1)) : IsClosed {x : P×P |
      |crossoverArcPathMeshIncrement n x.1 i|+|crossoverArcPathMeshIncrement n x.2 i|≤ρ} :=
    isClosed_le (((hInc i).comp continuous_fst).abs.add ((hInc i).comp continuous_snd).abs)
      continuous_const
  rw [show crossoverArcReferencePathChart n B ρ={x : P×P | ‖x‖≤B} ∩
      ⋂ i : Fin (n+1),{x : P×P |
        |crossoverArcPathMeshIncrement n x.1 i|+|crossoverArcPathMeshIncrement n x.2 i|≤ρ}
    from by ext x; simp [crossoverArcReferencePathChart]]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter h)

theorem dist_crossoverArcGrid_neighbour (n : ℕ) (i : Fin (n+1)) :
    dist (crossoverGridEndpoint n i.succ) (crossoverGridEndpoint n i.castSucc)=(1/(n+1):ℝ) := by
  change dist (((i.val+1:ℕ):ℝ)/(n+1)) ((i.val:ℝ)/(n+1))=_
  rw [Real.dist_eq,← sub_div,Nat.cast_succ,add_sub_cancel_left]
  exact abs_of_nonneg (by positivity)

theorem exists_crossoverArcReferencePathChart_measure_compl_le
    {μ : ℕ→ProbabilityMeasure (P×P)} {μ₀ : ProbabilityMeasure (P×P)}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    {η : ℝ} (hη : 0<η) :
    ∃ B≥0, ∀ ρ>0, ∀ᶠ n in atTop,
      (μ n : Measure (P×P)).real (crossoverArcReferencePathChart (N n) B ρ)ᶜ≤η := by
  let S := insert μ₀ (range μ)
  have hS : IsCompact (closure S) := hμ.isCompact_insert_range.closure
  have hTight := isTightMeasureSet_of_isCompact_closure hS
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨B₀,hB⟩ := hK.isBounded.exists_norm_le
  let B := max 0 B₀
  refine ⟨B,le_max_left _ _,?_⟩
  intro ρ hρ
  let F (z : (P×P)×unitInterval) := (z.1.1 z.2,z.1.2 z.2)
  have hF : Continuous F := by
    apply Continuous.prodMk
    · exact continuous_eval.comp ((continuous_fst.fst).prodMk continuous_snd)
    · exact continuous_eval.comp ((continuous_fst.snd).prodMk continuous_snd)
  have hUC := (hK.prod (isCompact_univ : IsCompact (univ:Set unitInterval))).uniformContinuousOn_of_continuous
    hF.continuousOn
  obtain ⟨a,ha,hNear⟩ := Metric.uniformContinuousOn_iff.mp hUC (ρ/2) (by positivity)
  have hMesh : Tendsto (fun n ↦ (1/(N n+1):ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  filter_upwards [hMesh.eventually (Iio_mem_nhds ha)] with n hn
  have hKsub : K⊆crossoverArcReferencePathChart (N n) B ρ := by
    intro x hx
    refine ⟨(hB x hx).trans (le_max_right _ _),?_⟩
    intro i
    let t := crossoverGridEndpoint (N n) i.succ
    let u := crossoverGridEndpoint (N n) i.castSucc
    have hDist : dist (x,t) (x,u)<a := by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      simpa only [t,u,dist_crossoverArcGrid_neighbour] using hn
    have h := hNear (x,t) ⟨hx,mem_univ _⟩ (x,u) ⟨hx,mem_univ _⟩ hDist
    change dist (x.1 t,x.2 t) (x.1 u,x.2 u)<ρ/2 at h
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
    change |x.1 t-x.1 u|+|x.2 t-x.2 u|≤ρ
    have h₁ := (le_max_left |x.1 t-x.1 u| |x.2 t-x.2 u|).trans h.le
    have h₂ := (le_max_right |x.1 t-x.1 u| |x.2 t-x.2 u|).trans h.le
    linarith
  let ν : Measure (P×P) := μ n
  have hν : ν∈{((m : ProbabilityMeasure (P×P)) : Measure (P×P)) | m∈S} :=
    ⟨μ n,mem_insert_of_mem _ (mem_range_self n),rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal hη.le
    ((ν.mono (compl_subset_compl.mpr hKsub)).trans (hTail ν hν))

end NHBandPoisson
