module

public import NHBandPoisson.CrossoverCompactFreeHeatScheduleLaw
public import NHBandPoisson.CrossoverCompactBridgeBlockKnots
public import NHBandPoisson.CrossoverGaussianUnitaryBlockGridReadout

/-! The free compact heat walk observed on a finite grid converges
to the ordered prefixes of independent heat increments at the
limiting durations. Repeated observations are allowed. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

def crossoverCompactFreeHeatGridLimit (k : ℕ) {r : ℕ} (v : Fin (r+1)→unitInterval) (T : ℝ) :
    ProbabilityMeasure (Fin (r+1)→G[k]) :=
  let s i := ((v i.succ:ℝ)-(v i.castSucc:ℝ))*T
  let μ : ProbabilityMeasure (Fin r→G[k]) := ⟨Measure.pi (fun i ↦
    (crossoverCompactHeatLaw k (s i):Measure (G[k]))),inferInstance⟩
  μ.map crossoverUnitaryPrefixes

set_option maxHeartbeats 15000000 in
theorem map_crossoverCompactFreeHeatGrid (k : ℕ) {r L : ℕ}
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    {t : ℝ} (ht : 0<t) :
    let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
    let d := crossoverBlockGridIntervalLength L 1 v
    let s i := (d i:ℝ)*t
    (Measure.pi (fun _ : Fin L ↦ η)).map (crossoverCompactFreeHeatGrid v)=
      (Measure.pi (fun i ↦ (crossoverCompactHeatLaw k (s i):Measure (G[k])))).map crossoverUnitaryPrefixes := by
  intro η d s
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  have hOffset (i : Fin (r+1)) :
      crossoverCompactBlockOffset d i.val=crossoverBlockGridIndex L 1 (v i) := by
    induction i using Fin.induction with
    | zero =>
      change crossoverCompactBlockOffset d 0=crossoverBlockGridIndex L 1 (v 0)
      rw [crossoverCompactBlockOffset_zero,hv₀,crossoverBlockGridIndex_zero]
    | succ i ih =>
      change crossoverCompactBlockOffset d (i.val+1)=crossoverBlockGridIndex L 1 (v i.succ)
      change crossoverCompactBlockOffset d i.val=crossoverBlockGridIntervalStart L 1 v i at ih
      rw [crossoverCompactBlockOffset_succ,ih]
      exact crossoverBlockGridIntervalStart_add_length L 1 v hv i
  have hLen : (∑ i,d i)=L := by
    have h := hOffset (Fin.last r)
    simpa only [Fin.val_last,hv₁,crossoverCompactBlockOffset_total,crossoverBlockGridIndex_one,Nat.div_one] using h
  let E : (Fin L→G[k]) ≃ᵐ (Fin (∑ i,d i)→G[k]) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ G[k]) (finCongr hLen)).symm
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin L ↦ η))
      (Measure.pi (fun _ : Fin (∑ i,d i) ↦ η)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin L ↦ η) (finCongr hLen)).symm
  have hRead : crossoverCompactFreeHeatGrid (U:=G[k]) v=
      (crossoverUnitaryPrefixes ∘ crossoverCompactHeatBlockProducts d) ∘ E := by
    funext x i
    change ginibreGroupIntervalProduct x 0 (crossoverBlockGridIndex L 1 (v i)*1)=_
    rw [Nat.mul_one,← hOffset i,ginibreGroupIntervalProduct_crossoverCompactBlockPrefix d hLen.le]
    rfl
  have hU : Measurable (crossoverUnitaryPrefixes (U:=G[k]) (r:=r)) :=
    continuous_crossoverUnitaryPrefixes.measurable
  have hB := measurable_crossoverCompactHeatBlockProducts (G:=G[k]) d
  rw [hRead,← Measure.map_map (hU.comp hB) E.measurable,hE.map_eq,
    ← Measure.map_map hU hB,map_crossoverCompactHeat_blockProducts k d ht]

set_option maxHeartbeats 17000000 in
theorem tendsto_probabilityMeasure_crossoverCompactFreeHeatGrid (k : ℕ) {r : ℕ}
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    {T : ℝ} (hT : 0<T) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (hTime : Tendsto (fun n ↦ (L n:ℝ)*t n) atTop (𝓝 T)) :
    let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n : ProbabilityMeasure (Fin (L n)→G[k]) :=
      ⟨Measure.pi (fun _ ↦ η n),by
        let := isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
        infer_instance⟩
    Tendsto (fun n ↦ (ν n).map (crossoverCompactFreeHeatGrid v)) atTop
      (𝓝 (crossoverCompactFreeHeatGridLimit k v T)) := by
  intro η ν
  let : PseudoMetricSpace G[k] := PseudoMetricSpace.induced (fun u : G[k] ↦ u.val)
    (inferInstanceAs (PseudoMetricSpace (Fin k→Fin k→ℂ)))
  let d n := crossoverBlockGridIntervalLength (L n) 1 v
  let s n (i : Fin r) := (d n i:ℝ)*t n
  let s₀ (i : Fin r) := ((v i.succ:ℝ)-(v i.castSucc:ℝ))*T
  have hV (i : Fin r) : (v i.castSucc:ℝ)≤(v i.succ:ℝ) := hv (show i.castSucc ≤ i.succ from Nat.le_succ _)
  have hs₀ (i : Fin r) : 0≤s₀ i := mul_nonneg (sub_nonneg.mpr (hV i)) hT.le
  have hs (i : Fin r) : Tendsto (fun n ↦ s n i) atTop (𝓝 (s₀ i)) := by
    have h := (tendsto_crossoverBlockGridIntervalLength_div_length Nat.one_pos v hv L hL i).mul hTime
    simp only [Nat.cast_one,div_one] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    change ((d n i:ℝ)/(L n:ℝ))*((L n:ℝ)*t n)=_
    have hL₁ : (L n:ℝ)≠0 := (Nat.cast_pos.mpr (show 0<L n from hn)).ne'
    rw [← mul_assoc,div_mul_cancel₀ _ hL₁]
  have hZero (i : Fin r) (hi : s₀ i=0) : ∀ᶠ n in atTop,s n i=0 := by
    have he : v i.succ=v i.castSucc := Subtype.ext
      (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hT.ne'))
    apply Eventually.of_forall
    intro n
    simp only [s,d,crossoverBlockGridIntervalLength,crossoverBlockGridIntervalStart,he,Nat.sub_self,Nat.cast_zero,zero_mul]
  let P n : ProbabilityMeasure (Fin r→G[k]) :=
    ⟨Measure.pi (fun i ↦ (crossoverCompactHeatLaw k (s n i):Measure (G[k]))),inferInstance⟩
  let Q : ProbabilityMeasure (Fin r→G[k]) :=
    ⟨Measure.pi (fun i ↦ (crossoverCompactHeatLaw k (s₀ i):Measure (G[k]))),inferInstance⟩
  have hU : Measurable (crossoverUnitaryPrefixes (U:=G[k]) (r:=r)) :=
    continuous_crossoverUnitaryPrefixes.measurable
  have hTV := tendsto_tvDist_crossoverCompactFreeHeatSchedule k s s₀ hs₀ hs hZero
  have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P (fun _ ↦ Q)
    (fun _ ↦ crossoverUnitaryPrefixes) (fun _ ↦ hU) hTV (tendsto_const_nhds (x:=Q.map crossoverUnitaryPrefixes))
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
  exact (map_crossoverCompactFreeHeatGrid k v hv hv₀ hv₁ (ht n)).symm

end NHBandPoisson
