module

public import NHBandPoisson.CrossoverContinuousShearFreezing
public import NHBandPoisson.CrossoverRoundedShearMesh
public import NHBandPoisson.WeakProbabilityCouplingApproximation

/-! The jointly converging frozen meshes approximate the full
randomly weighted free shear row on the original lattice. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×U[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

set_option maxHeartbeats 11500000 in
theorem crossoverCyclicComplexContinuousShear_mesh_approximation
    {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    (k : ℕ) (μ : ℕ→ProbabilityMeasure X) {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (w : X×unitInterval→M[k]) (hw : Continuous w)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ((crossoverBrownianBridgePathLaw t).prod (crossoverGaussianEndpointLaw t)).map
      openBulkPathFromEndpoint
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let P (n : ℕ) := (μ n).prod (ν n)
    let s (n : ℕ) (i : Fin (l n+1)) := crossoverGridEndpoint (l n) i.castSucc
    let a (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.castSucc
    let b (m : ℕ) (j : Fin (m+1)) := crossoverGridEndpoint m j.succ
    let r (m n : ℕ) (i : Fin (l n+1)) := a m (crossoverLatticeCell m (s n i))
    let v (m : ℕ) (x : X) (j : Fin (m+1)) :=
      gaussianComplexMatrixRealification (w (x,a m j))ᴴ
    let T (n : ℕ) (e : Fin (l n+1)→unitInterval) (x : X×D[k,l n]) :=
      (x.1,crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (w (x.1,e i))ᴴ) x.2)
    let Q₀ := μ₀.prod (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))
    let F (m : ℕ) (x : X×(U[k]→C(unitInterval,ℝ))) :=
      (x.1,crossoverMatrixMeshPath (a m) (b m) (v m x.1) x.2)
    (∀ m,Tendsto (fun n ↦ (P n).map (T n (r m n))) atTop (𝓝 (Q₀.map (F m)))) ∧
    (∀ m j,Tendsto (fun n ↦ (P n).map (fun x ↦ (T n (r m n) x,T n (r j n) x))) atTop
      (𝓝 (Q₀.map (fun x ↦ (F m x,F j x))))) ∧
    (∀ ε>0,∀ η>0,∀ᶠ m in atTop,∀ᶠ n in atTop,
      (P n:Measure (X×D[k,l n])).real {x | ε<dist (T n (s n) x) (T n (r m n) x)}≤η) := by
  intro t Q ν P s a b r v T Q₀ F
  let A (m n : ℕ) (j : Fin (m+1)) := crossoverRoundShearEndpoint (l n) (a m j)
  let B (m n : ℕ) (j : Fin (m+1)) := crossoverRoundShearEndpoint (l n) (b m j)
  have hAB (m n : ℕ) (j : Fin (m+1)) : (A m n j).val ≤ (B m n j).val := by
    apply crossoverRoundShearEndpoint_mono (l n)
    change (j.val:ℝ)/(m+1:ℝ)≤(j.succ.val:ℝ)/(m+1:ℝ)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) (by positivity)
  have hA (m : ℕ) : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ A m n) atTop (𝓝 (a m)) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_crossoverRoundShearEndpoint l hL (a m j)
  have hB (m : ℕ) : Tendsto (fun n ↦ crossoverGridEndpoint (l n) ∘ B m n) atTop (𝓝 (b m)) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_crossoverRoundShearEndpoint l hL (b m j)
  have hv (m : ℕ) : Continuous (v m) := by
    apply continuous_pi
    intro j
    exact continuous_gaussianComplexMatrixRealification.comp
      (continuous_id.matrix_conjTranspose.comp (hw.comp (continuous_id.prodMk continuous_const)))
  let Wm (m n : ℕ) (x : X) (i : Fin (l n+1)) :=
    ∑ e,if (A m n e).val ≤ i.val ∧ i.val < (B m n e).val then v m x e else 0
  have hWt (m n : ℕ) (x : X) (i : Fin (l n+1)) :
      Wm m n x i=gaussianComplexMatrixRealification (w (x,r m n i))ᴴ := by
    let j := crossoverLatticeCell m (s n i)
    have hMem (e : Fin (m+1)) : (A m n e).val ≤ i.val ∧ i.val < (B m n e).val ↔ j=e :=
      crossoverRoundedShearMesh_mem_iff (l n) m i e
    calc
      _ = ∑ e : Fin (m+1),if j=e then v m x e else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [hMem e]
      _ = _ := by simp [v,r,j]
  refine ⟨?_,?_,?_⟩
  · intro m
    apply (tendsto_crossoverCyclicComplexMatrixMeshJointLaw k μ hμ q hq₀ hq₀' hδ hδ'
      hq hBulk hQL l hL W hW hτ hRatio (A m) (B m) (hAB m) (v m) (hv m) (a m) (b m) (hA m) (hB m)).congr
    intro n
    congr 1
    funext x
    change (x.1,crossoverGaussianBlockPrefixPath (Wm m n x.1) x.2)=T n (r m n) x
    unfold T
    rw [show Wm m n x.1=_ from funext (hWt m n x.1)]
  · intro m j
    let H := U[k]→C(unitInterval,ℝ)
    let M (s : ℕ) := (Fin (s+1)→unitInterval)×(Fin (s+1)→unitInterval)
    let E (n : ℕ) : M m×M j :=
      ((crossoverGridEndpoint (l n) ∘ A m n,crossoverGridEndpoint (l n) ∘ B m n),
        (crossoverGridEndpoint (l n) ∘ A j n,crossoverGridEndpoint (l n) ∘ B j n))
    let E₀ : M m×M j := ((a m,b m),(a j,b j))
    let R (n : ℕ) := crossoverCyclicComplexDriverPathLaw k (l n) (q n) (W n)
    let D (p : (M m×M j)×(X×H)) :=
      ((p.2.1,crossoverMatrixMeshPath p.1.1.1 p.1.1.2 (v m p.2.1) p.2.2),
        (p.2.1,crossoverMatrixMeshPath p.1.2.1 p.1.2.2 (v j p.2.1) p.2.2))
    have hD : Continuous D := by
      have h₁ : Continuous (fun p : (M m×M j)×(X×H) ↦ ((p.1.1.1,p.1.1.2,v m p.2.1),p.2.2)) :=
        (continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.prodMk ((hv m).comp continuous_snd.fst))).prodMk continuous_snd.snd
      have h₂ : Continuous (fun p : (M m×M j)×(X×H) ↦ ((p.1.2.1,p.1.2.2,v j p.2.1),p.2.2)) :=
        (continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.prodMk ((hv j).comp continuous_snd.fst))).prodMk continuous_snd.snd
      exact (continuous_snd.fst.prodMk (continuous_crossoverMatrixMeshPath.comp h₁)).prodMk
        (continuous_snd.fst.prodMk (continuous_crossoverMatrixMeshPath.comp h₂))
    have hR : Tendsto R atTop (𝓝 (ProbabilityMeasure.pi (fun _ : U[k] ↦ Q))) :=
      tendsto_crossoverCyclicComplexDriverPathLaw k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio
    have hP : Tendsto (fun n ↦ (μ n).prod (R n)) atTop (𝓝 Q₀) :=
      ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμ.prodMk_nhds hR)
    have hE : Tendsto E atTop (𝓝 E₀) :=
      ((hA m).prodMk_nhds (hB m)).prodMk_nhds ((hA j).prodMk_nhds (hB j))
    refine ((continuous_probabilityMeasure_map_of_joint_continuous hD).continuousAt.tendsto.comp
      (hE.prodMk_nhds hP)).congr (fun n ↦ ?_)
    let L := crossoverCyclicComplexDriverPaths (k:=k) (n:=l n)
    have hL' : Measurable L := (continuous_crossoverCyclicComplexDriverPaths k (l n)).measurable
    have hId : (μ n).map (id:X→X)=μ n := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
    have hProd : (μ n).prod (R n)=(P n).map (Prod.map id L) := calc
      _ = ((μ n).map id).prod ((ν n).map L) := by rw [hId]; rfl
      _ = _ := ProbabilityMeasure.map_prod_map (μ n) (ν n) measurable_id hL'
    let Dn (p : X×H) := D (E n,p)
    have hDn : Measurable Dn := (hD.comp (continuous_const.prodMk continuous_id)).measurable
    change ((μ n).prod (R n)).map Dn=_
    rw [hProd]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map hDn (measurable_id.prodMap hL')]
    congr 1
    funext x
    have hGrid (s : ℕ) : crossoverMatrixMeshPath (crossoverGridEndpoint (l n) ∘ A s n)
        (crossoverGridEndpoint (l n) ∘ B s n) (v s x.1) (L x.2)=
          (T n (r s n) x).2 := by
      exact (crossoverGaussianBlockPrefixPath_eq_crossoverMatrixMeshPath (l n)
        (A s n) (B s n) (hAB s n) (v s x.1) x.2).symm.trans
        (congrArg (fun W ↦ crossoverGaussianBlockPrefixPath W x.2) (funext (hWt s n x.1)))
    change ((x.1,crossoverMatrixMeshPath _ _ (v m x.1) (L x.2)),
      (x.1,crossoverMatrixMeshPath _ _ (v j x.1) (L x.2)))=_
    rw [hGrid m,hGrid j]
  · have hR : ∀ᶠ n in atTop,(l n+1:ℝ)/W n≤τ+1 :=
      (hRatio.eventually_lt_const (by linarith)).mono fun _ hx ↦ hx.le
    have hMesh (d : ℝ) (hd : 0<d) :
        ∀ᶠ m in atTop,∀ᶠ n in atTop,∀ i,dist (s n i) (r m n i)<d := by
      have hm := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd
      filter_upwards [hm] with m hm
      exact Eventually.of_forall fun n i ↦ (dist_crossoverShearMeshLeft_le m (s n i)).trans_lt hm
    have hP (n : ℕ) : (P n:Measure (X×D[k,l n]))=(μ n:Measure X).prod
        (multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n))) := rfl
    simpa only [hP,T,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      using eventually_crossoverContinuousShear_freezing_tail k μ hμ w hw l q W hδ hq hBulk hW hR
        s r hMesh

end NHBandPoisson
