module

public import NHBandPoisson.CrossoverContinuousShearLimit
public import NHBandPoisson.CrossoverMatrixShearMeshClosure

/-! A mark that is independent of the limiting frozen state and free
paths remains independent after the random weighted shear integration. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k × Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1) × U[k])
local notation "C[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])
local notation "H[" k "]" => U[k] → C(unitInterval,ℝ)

attribute [local irreducible] crossoverCyclicComplexDriverPaths crossoverMatrixMeshPath
  crossoverGaussianBlockPrefixPath crossoverMatrixRowEndpointCrossMoment

set_option maxHeartbeats 2800000 in
theorem exists_tendsto_crossoverMarkedContinuousShearLaw
    {M X : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [CompleteSpace M] [Nonempty M]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (k : ℕ) (μ : ℕ → ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X × unitInterval → C[k]) (hw : Continuous w)
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (hτ : 0 ≤ τ) (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (ρ : ∀ n, ProbabilityMeasure (M × (X × D[k,l n]))) (G : ProbabilityMeasure M)
    (hMarg : ∀ n, (ρ n).map Prod.snd = (μ n).prod
      (⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)), inferInstance⟩ :
        ProbabilityMeasure D[k,l n]))
    (hMarked : Tendsto (fun n ↦ (ρ n).map (Prod.map id (Prod.map id (crossoverCyclicComplexDriverPaths (k := k) (n := l n)))))
      atTop (𝓝 (G.prod (μ₀.prod (ProbabilityMeasure.pi (fun _ : U[k] ↦
        crossoverBrownianFreeDriverLaw (3 * (τ/2) / (2 * (1-q₀))))))))) :
    let t := 3 * (τ/2) / (2 * (1-q₀))
    let P₀ := μ₀.prod (ProbabilityMeasure.pi (fun _ : U[k] ↦ crossoverBrownianFreeDriverLaw t))
    let s (n : ℕ) (i : Fin (l n+1)) := crossoverGridEndpoint (l n) i.castSucc
    let T (n : ℕ) (e : Fin (l n+1) → unitInterval) (p : X × D[k,l n]) :=
      (p.1, crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (w (p.1,e i))ᴴ) p.2)
    ∃ F : (X × H[k]) → X × V[k], Measurable F ∧
      Tendsto (fun n ↦ (ρ n).map (Prod.map id (T n (s n)))) atTop (𝓝 (G.prod (P₀.map F))) := by
  intro t P₀ s T
  let a (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
  let b (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
  let r (m n : ℕ) (i : Fin (l n+1)) := a m (crossoverLatticeCell m (s n i))
  let v (m : ℕ) (x : X) (j : Fin (m+1)) := gaussianComplexMatrixRealification (w (x,a m j))ᴴ
  let F (m : ℕ) (p : X × H[k]) := (p.1,crossoverMatrixMeshPath (a m) (b m) (v m p.1) p.2)
  let L (n : ℕ) := crossoverCyclicComplexDriverPaths (k := k) (n := l n)
  obtain ⟨F₀, hF₀, hApprox₀, _⟩ := exists_tendsto_crossoverCyclicComplexContinuousShearLaw
    k μ hμ w hw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
  have hApprox₀' : TendstoInMeasure (P₀ : Measure (X × H[k])) F atTop F₀ := hApprox₀
  have hT (n : ℕ) (e : Fin (l n+1) → unitInterval) : Continuous (T n e) := by
    have hArg : Continuous (fun x : X × D[k,l n] ↦
        ((fun i ↦ gaussianComplexMatrixRealification (w (x.1,e i))ᴴ),x.2)) := by
      refine (continuous_pi fun i ↦ ?_).prodMk continuous_snd
      exact continuous_gaussianComplexMatrixRealification.comp
        (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_fst.prodMk continuous_const)))
    exact continuous_fst.prodMk (continuous_crossoverGaussianBlockPrefixPath_joint.comp hArg)
  have hv (m : ℕ) : Continuous (v m) := continuous_pi fun j ↦
    continuous_gaussianComplexMatrixRealification.comp
      (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_id.prodMk continuous_const)))
  let E (m : ℕ) := (Fin (m+1) → unitInterval) × (Fin (m+1) → unitInterval)
  let B (m : ℕ) (p : E m × (M × (X × H[k]))) :=
    (p.2.1, (p.2.2.1, crossoverMatrixMeshPath p.1.1 p.1.2 (v m p.2.2.1) p.2.2.2))
  have hB (m : ℕ) : Continuous (B m) := by
    have hArg : Continuous (fun p : E m × (M × (X × H[k])) ↦
      ((p.1.1,p.1.2,v m p.2.2.1),p.2.2.2)) :=
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk ((hv m).comp continuous_snd.snd.fst))).prodMk
        continuous_snd.snd.snd
    exact continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk (continuous_crossoverMatrixMeshPath.comp hArg))
  have hF (m : ℕ) : Measurable (F m) := by
    have ha : Continuous (fun p : X × H[k] ↦ ((a m,b m,v m p.1),p.2)) :=
      (continuous_const.prodMk (continuous_const.prodMk ((hv m).comp continuous_fst))).prodMk continuous_snd
    exact (continuous_fst.prodMk (continuous_crossoverMatrixMeshPath.comp ha)).measurable
  have hLim₀ : Tendsto (fun m ↦ P₀.map (F m)) atTop (𝓝 (P₀.map F₀)) := by
    have h := (hApprox₀'.tendstoInDistribution fun m ↦ (hF m).aemeasurable).tendsto
    exact h.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl
  refine ⟨F₀, hF₀, tendsto_probabilityMeasure_map_of_coupled_approximants ρ
    (fun n ↦ measurable_id.prodMap (hT n _).measurable)
    (fun m n ↦ measurable_id.prodMap (hT n (r m n)).measurable)
    (Q := fun m ↦ G.prod (P₀.map (F m)))
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hLim₀))
    ?_ ?_⟩
  · intro m
    let A (n : ℕ) (j : Fin (m+1)) := crossoverRoundShearEndpoint (l n) (a m j)
    let B' (n : ℕ) (j : Fin (m+1)) := crossoverRoundShearEndpoint (l n) (b m j)
    let Z (n : ℕ) : E m := (crossoverGridEndpoint (l n) ∘ A n,crossoverGridEndpoint (l n) ∘ B' n)
    have hAB (n : ℕ) (j : Fin (m+1)) : (A n j).val ≤ (B' n j).val := by
      apply crossoverRoundShearEndpoint_mono
      change (j.val:ℝ)/(m+1:ℝ) ≤ (j.succ.val:ℝ)/(m+1:ℝ)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) (by positivity)
    have hZ : Tendsto Z atTop (𝓝 (a m,b m)) :=
      (tendsto_pi_nhds.mpr (fun j ↦ tendsto_crossoverRoundShearEndpoint l hL (a m j))).prodMk_nhds
        (tendsto_pi_nhds.mpr (fun j ↦ tendsto_crossoverRoundShearEndpoint l hL (b m j)))
    have h := (continuous_probabilityMeasure_map_of_joint_continuous (hB m)).continuousAt.tendsto.comp
      (hZ.prodMk_nhds hMarked)
    have hQ : (G.prod P₀).map (fun p ↦ B m ((a m,b m),p)) = G.prod (P₀.map (F m)) := by
      change (G.prod P₀).map (Prod.map id (F m)) = _
      rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id (hF m),
        show G.map id = G from ProbabilityMeasure.toMeasure_injective Measure.map_id]
    change Tendsto _ atTop (𝓝 ((G.prod P₀).map (fun p ↦ B m ((a m,b m),p)))) at h
    rw [hQ] at h
    refine h.congr fun n ↦ ?_
    have hL' : Measurable (L n) := (continuous_crossoverCyclicComplexDriverPaths k (l n)).measurable
    let Bn (p : M × (X × H[k])) := B m (Z n,p)
    have hBn : Measurable Bn := ((hB m).comp (continuous_const.prodMk continuous_id)).measurable
    apply ProbabilityMeasure.toMeasure_injective
    change ((ρ n : Measure _).map (Prod.map id (Prod.map id (L n)))).map Bn =
      (ρ n : Measure _).map (Prod.map id (T n (r m n)))
    rw [Measure.map_map hBn (measurable_id.prodMap (measurable_id.prodMap hL'))]
    congr 1
    funext p
    have hGrid := crossoverGaussianBlockPrefixPath_eq_crossoverMatrixMeshPath (l n) (A n) (B' n)
      (hAB n) (v m p.2.1) p.2.2
    let Wm (i : Fin (l n+1)) := ∑ j, if (A n j).val ≤ i.val ∧ i.val < (B' n j).val then v m p.2.1 j else 0
    have hWt (i : Fin (l n+1)) : Wm i = gaussianComplexMatrixRealification (w (p.2.1,r m n i))ᴴ := by
      let j := crossoverLatticeCell m (s n i)
      have hMem (e : Fin (m+1)) : (A n e).val ≤ i.val ∧ i.val < (B' n e).val ↔ j=e :=
        crossoverRoundedShearMesh_mem_iff (l n) m i e
      unfold Wm
      simp_rw [hMem]
      simp [j,v,r]
    have hGrid' : crossoverMatrixMeshPath (Z n).1 (Z n).2 (v m p.2.1) (L n p.2.2) =
        crossoverGaussianBlockPrefixPath Wm p.2.2 := by
      unfold L crossoverCyclicComplexDriverPaths
      simpa only [Z, Wm] using hGrid.symm
    change (p.1,(p.2.1,crossoverMatrixMeshPath (Z n).1 (Z n).2 (v m p.2.1) (L n p.2.2))) =
      Prod.map id (T n (r m n)) p
    rw [hGrid']
    rw [funext hWt]
    rfl
  · intro ε hε η hη
    have h := (crossoverCyclicComplexContinuousShear_mesh_approximation k μ hμ w hw q
      hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio).2.2 ε hε η hη
    filter_upwards [h] with m hm
    filter_upwards [hm] with n hn
    let S := {p : X × D[k,l n] | ε < dist (T n (s n) p) (T n (r m n) p)}
    have hS : MeasurableSet S := measurableSet_lt measurable_const
      ((hT n _).measurable.dist (hT n _).measurable)
    have he : {p : M × (X × D[k,l n]) | ε < dist (Prod.map id (T n (s n)) p)
        (Prod.map id (T n (r m n)) p)} = Prod.snd ⁻¹' S := by
      ext p
      change ε < dist (p.1, T n (s n) p.2) (p.1, T n (r m n) p.2) ↔ _
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      rfl
    rw [he, measureReal_def, ← Measure.map_apply measurable_snd hS]
    have hM := congrArg ProbabilityMeasure.toMeasure (hMarg n)
    rw [ProbabilityMeasure.toMeasure_map] at hM
    rw [hM]
    exact hn

end NHBandPoisson
