module

public import NHBandPoisson.CrossoverCompactBridgeLongReturn
public import NHBandPoisson.CrossoverCompactBridgePathLimit
public import NHBandPoisson.CrossoverCompactBridgeGridInterpolationError
public import NHBandPoisson.GinibreHaarFreeIncrements
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! At diverging total time, the compact bridge at any fixed collection
of distinct interior times converges in total variation to independent
Haar matrices. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem tendsto_ginibreSpectralHeatKernel_atTop {k : ℕ} (hk : 0<k) (u : U[k]) :
    Tendsto (fun t ↦ ginibreSpectralHeatKernel k t u) atTop (𝓝 1) := by
  have h := ((continuous_eval_const u).tendsto (1:C(U[k],ℂ))).comp (tendsto_ginibreUnitarySpectralHeat_atTop hk)
  have hR := (Complex.continuous_re.tendsto (1:ℂ)).comp h
  simpa only [Function.comp_def,ginibreSpectralHeatKernel,ginibreUnitaryHeatReal,
    Complex.one_re,ENNReal.ofReal_one] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR

theorem tendsto_tvDist_crossoverCompactBridgeSchedule_haar {k : ℕ} (hk : 0<k) (m : ℕ)
    (s : ℕ→Fin (m+1)→ℝ) (r : ℕ→ℝ) (hs : ∀ n i,0<s n i) (hr : ∀ n,0<r n)
    (hS : ∀ i,Tendsto (fun n ↦ s n i) atTop atTop) (hR : Tendsto r atTop atTop) :
    let μ := Measure.pi (fun _ : Fin (m+1) ↦ H[k])
    Tendsto (fun n ↦ tvDist (crossoverCompactBridgeScheduleLaw k m (s n) (hs n) (hr n) : Measure _) μ)
      atTop (𝓝 0) := by
  intro μ
  have ht : Tendsto (fun n ↦ (∑ i,s n i)+r n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ ↦ (hs n i).le))) hR
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one μ
    (fun n ↦ crossoverCompactBridgeScheduleDensity k (s n) (r n)) (fun _ ↦ 1)
    (fun n ↦ measurable_crossoverCompactBridgeScheduleDensity k _ _) measurable_const
    (fun n ↦ lintegral_crossoverCompactBridgeScheduleDensity k m (s n) (hs n) (hr n))
    (by simp [μ]) (by
      apply ae_of_all
      intro u
      have hTot := (tendsto_ginibreSpectralHeatKernel_atTop hk 1).comp ht
      have hInv := tendsto_inv_iff.2 hTot
      have hProd := ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
        (fun i _ ↦ (tendsto_ginibreSpectralHeatKernel_atTop hk (u i)).comp (hS i))
        (fun _ _ ↦ ENNReal.one_ne_top)
      simp only [Finset.prod_const_one] at hProd
      have hTail := (tendsto_ginibreSpectralHeatKernel_atTop hk (ginibreOrderedFinProduct u)⁻¹).comp hR
      have hNum := ENNReal.Tendsto.mul hProd (Or.inr ENNReal.one_ne_top) hTail (Or.inr ENNReal.one_ne_top)
      simp only [mul_one,inv_one] at hInv hNum
      simpa only [Function.comp_def,crossoverCompactBridgeScheduleDensity,mul_one] using
        ENNReal.Tendsto.mul hInv (Or.inr ENNReal.one_ne_top) hNum (Or.inr ENNReal.one_ne_top))
  change Tendsto (fun n ↦ tvDist (μ.withDensity (crossoverCompactBridgeScheduleDensity k (s n) (r n))) μ) atTop (𝓝 0)
  simpa only [withDensity_const,one_smul] using h

private theorem compact_prefixProduct_increments {G : Type*} [Group G] (m : ℕ)
    (x : Fin (m+1)→G) (i : Fin (m+1)) :
    ginibreGroupIntervalProduct (ginibrePathIncrements m x) 0 (i.val+1)=x i := by
  induction i using Fin.induction with
  | zero => exact (ginibreGroupIntervalProduct_single _ (0:Fin (m+1))).trans (ginibrePathIncrements_zero m x)
  | succ i ih =>
    let y := ginibrePathIncrements m x
    have h := ginibreGroupIntervalProduct_add_adjacent y (Nat.zero_le (i.val+1)) (Nat.le_succ _) (Nat.succ_le_of_lt i.succ.isLt)
    have hOne := ginibreGroupIntervalProduct_single y i.succ
    change ginibreGroupIntervalProduct y 0 ((i.val+1)+1)=x i.succ
    change ginibreGroupIntervalProduct y (i.val+1) ((i.val+1)+1)=y i.succ at hOne
    change ginibreGroupIntervalProduct y 0 (i.val+1)=x i.castSucc at ih
    rw [← h,hOne,ih]
    simp [y,ginibrePathIncrements_succ]

theorem map_crossoverCompactBlockReadout_haar (k m : ℕ) :
    let μ := Measure.pi (fun _ : Fin (m+1) ↦ H[k])
    μ.map (crossoverCompactBlockReadout k (m+1))=
      μ.map (fun u i ↦ crossoverCompactUnitaryEmbedding (u i)) := by
  intro μ
  have h := measurePreserving_ginibrePathIncrements (H[k]) m
  calc
    _ = (μ.map (ginibrePathIncrements m)).map (crossoverCompactBlockReadout k (m+1)) := by rw [h.map_eq]
    _ = _ := by
      rw [Measure.map_map (measurable_crossoverCompactBlockReadout _ _) h.measurable]
      congr 1
      funext x i
      exact congrArg crossoverCompactUnitaryEmbedding (compact_prefixProduct_increments m x i)

theorem tendsto_tvDist_crossoverCompactBridge_interior_haar {k : ℕ} (hk : 0<k) (m : ℕ)
    (s : Fin (m+1)→ℝ) (hs : ∀ i,0<s i) (hsum : (∑ i,s i)<1)
    (T : ℕ→ℝ) (hT : ∀ n,0<T n) (hTop : Tendsto T atTop atTop)
    (P : ℕ→ProbabilityMeasure C(unitInterval,V[k])) (hP : ∀ n,crossoverCompactBridgeHasSchedules k (hT n) (P n)) :
    let times := crossoverCompactScheduleTime s (fun i ↦ (hs i).le) hsum.le
    let μ := Measure.pi (fun _ : Fin (m+1) ↦ H[k])
    Tendsto (fun n ↦ tvDist (((P n).map (fun f ↦ fun i ↦ f (times i))) : Measure _)
      (μ.map (fun u i ↦ crossoverCompactUnitaryEmbedding (u i)))) atTop (𝓝 0) := by
  intro times μ
  have h := tendsto_tvDist_crossoverCompactBridgeSchedule_haar hk m (fun n i ↦ s i*T n)
    (fun n ↦ (1-∑ i,s i)*T n) (fun n i ↦ mul_pos (hs i) (hT n)) (fun n ↦ mul_pos (sub_pos.mpr hsum) (hT n))
    (fun i ↦ hTop.const_mul_atTop (hs i)) (hTop.const_mul_atTop (sub_pos.mpr hsum))
  apply squeeze_zero (fun _ ↦ tvDist_nonneg) _ h
  intro n
  rw [hP n m s hs hsum,← map_crossoverCompactBlockReadout_haar k m]
  rw [ProbabilityMeasure.toMeasure_map]
  exact tvDist_map_le_of_measurable _ _ (measurable_crossoverCompactBlockReadout k (m+1))

/-- The finite lattice statement allows a different mesh and observation
block sizes at every index; only the heat time of each block must diverge. -/
theorem tendsto_tvDist_crossoverCompactBridge_latticeBlocks_haar {k : ℕ} (hk : 0<k) (m : ℕ)
    (d : ℕ→Fin (m+1)→ℕ) (r : ℕ→ℕ) (t : ℕ→ℝ) (hd : ∀ n i,0<d n i) (ht : ∀ n,0<t n)
    (hS : ∀ i,Tendsto (fun n ↦ (d n i:ℝ)*t n) atTop atTop)
    (hR : Tendsto (fun n ↦ (r n+1:ℝ)*t n) atTop atTop) :
    let L n := ∑ i,d n i
    let V (n : ℕ) (x : Fin (L n+r n+1)→U[k]) :=
      crossoverCompactHeatBlockProducts (d n) (fun i ↦ x (Fin.castSucc (Fin.castAdd (r n) i)))
    Tendsto (fun n ↦ tvDist ((ginibreSpectralHeatBridge k (t n) (L n+r n)).map (V n))
      (Measure.pi (fun _ : Fin (m+1) ↦ H[k]))) atTop (𝓝 0) := by
  intro L V
  have h := tendsto_tvDist_crossoverCompactBridgeSchedule_haar hk m (fun n i ↦ (d n i:ℝ)*t n)
    (fun n ↦ (r n+1:ℝ)*t n) (fun n i ↦ mul_pos (Nat.cast_pos.mpr (hd n i)) (ht n))
    (fun n ↦ mul_pos (by positivity) (ht n)) hS hR
  apply h.congr
  intro n
  exact congrArg (fun ν ↦ tvDist ν (Measure.pi (fun _ : Fin (m+1) ↦ H[k])))
    (map_crossover_compactBridge_blockProducts k (m+1) (r n) (d n) (hd n) (ht n)).symm

end NHBandPoisson
