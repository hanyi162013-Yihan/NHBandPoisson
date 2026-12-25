module

public import NHBandPoisson.CrossoverGaussianUnitaryBlockGridReadout
public import NHBandPoisson.CrossoverGaussianUnitaryTail
public import NHBandPoisson.CompactReadoutL1

/-! A fixed block length delays each unitary observation by fewer than
one block. This has vanishing mean effect on a fixed finite grid. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k r : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverBlockGridIndex_one_sub_bounds (L : ℕ) {d : ℕ} (hd : 0<d) (s : unitInterval) :
    let a := crossoverBlockGridIndex L d s*d
    let b := crossoverBlockGridIndex L 1 s*1
    a≤b ∧ b-a<d := by
  intro a b
  have ha := crossoverBlockGridIndex_bounds L hd s
  rw [Nat.mul_comm d] at ha
  have hb : (b:ℝ)≤(L:ℝ)*(s:ℝ) := by
    simpa only [b,Nat.one_mul,Nat.mul_one] using (crossoverBlockGridIndex_bounds L Nat.one_pos s).1
  have hb₀ : b=⌊(L:ℝ)*(s:ℝ)⌋₊ := by simp [b,crossoverBlockGridIndex]
  have hab : a≤b := by
    rw [hb₀]
    exact Nat.le_floor ha.1
  refine ⟨hab,?_⟩
  have hbd : b<a+d := by exact_mod_cast hb.trans_lt ha.2
  omega

set_option maxHeartbeats 15000000 in
theorem tendsto_integral_norm_crossoverGaussianUnitaryGridTests_sub_zero [Nonempty (Fin k)]
    {d : ℕ} (hd : 0<d) (v : Fin (r+1)→unitInterval)
    (L : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (g : C(Fin (r+1)→G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let U n := crossoverGaussianUnitaryBlockGrid (L:=L n) 1 v (t n)
    let V n := crossoverGaussianUnitaryBlockGrid (L:=L n) d v (t n)
    Tendsto (fun n ↦ ∫ x,‖g (U n x)-g (V n x)‖ ∂ν n) atTop (𝓝 0) := by
  intro ν U V
  let : MetricSpace G := MetricSpace.induced (fun u : G ↦ (u.val : M))
    Subtype.val_injective Matrix.instL2OpNormedAddCommGroup.toMetricSpace
  let a n i := crossoverBlockGridIndex (L n) d (v i)*d
  let b n i := crossoverBlockGridIndex (L n) 1 (v i)*1
  have hab (n : ℕ) (i : Fin (r+1)) : a n i≤b n i :=
    (crossoverBlockGridIndex_one_sub_bounds (L n) hd (v i)).1
  have hb (n : ℕ) (i : Fin (r+1)) : b n i≤L n := mul_crossoverBlockGridIndex_le _ _ _
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverGaussianUnitaryBlockGrid _ _ _
  have hV (n : ℕ) : Measurable (V n) := measurable_crossoverGaussianUnitaryBlockGrid _ _ _
  let D n (x : Fin (L n)×I→ℝ) (i : Fin (r+1)) := dist (U n x i) (V n x i)
  have hD (n : ℕ) (x : Fin (L n)×I→ℝ) (i : Fin (r+1)) :
      D n x i=‖(U n x i).val-(V n x i).val‖ := by
    change dist (U n x i).val (V n x i).val=_
    rw [dist_eq_norm]
  have hTwo (n : ℕ) (x : Fin (L n)×I→ℝ) (i : Fin (r+1)) : D n x i≤2 := by
    rw [hD]
    exact (norm_sub_le _ _).trans_eq (by rw [CStarRing.norm_coe_unitary,CStarRing.norm_coe_unitary]; norm_num)
  have hI (n : ℕ) : Integrable (fun x ↦ dist (U n x) (V n x)) (ν n) := by
    refine (integrable_const (2:ℝ)).mono' ((hU n).dist (hV n)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    exact (dist_pi_le_iff (by norm_num)).mpr (hTwo n x)
  have hDi (n : ℕ) (i : Fin (r+1)) : Integrable (fun x ↦ D n x i) (ν n) := by
    have hMeas := ((measurable_pi_apply i).comp (hU n)).dist ((measurable_pi_apply i).comp (hV n))
    refine (integrable_const (2:ℝ)).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hTwo n x i
  let C := (Fintype.card I:ℝ)*(∫ z : ℝ,|z| ∂gaussianReal 0 1)
  have hC : 0≤C := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hStep (n : ℕ) (i : Fin (r+1)) : (∫ x,D n x i ∂ν n)≤(d*C)*Real.sqrt (t n) := by
    have hRem : b n i-a n i≤d := (crossoverBlockGridIndex_one_sub_bounds (L n) hd (v i)).2.le
    have hu (x : Fin (L n)×I→ℝ) :
        U n x i=crossoverGaussianUnitaryPrefix (t n) x (hb n i) :=
      ginibreGroupIntervalProduct_prefix (crossoverGaussianUnitaryStep (t n) x) (hb n i)
    have hv (x : Fin (L n)×I→ℝ) :
        V n x i=crossoverGaussianUnitaryPrefix (t n) x ((hab n i).trans (hb n i)) :=
      ginibreGroupIntervalProduct_prefix (crossoverGaussianUnitaryStep (t n) x) ((hab n i).trans (hb n i))
    simp_rw [hD,hu,hv]
    refine (integral_norm_crossoverGaussianUnitaryPrefix_sub_interval_le (k:=k) (ht n) (hab n i) (hb n i)).trans ?_
    calc
      _ = ((b n i-a n i:ℕ):ℝ)*C*Real.sqrt (t n) := by unfold C; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hRem) hC) (Real.sqrt_nonneg _)
  have hUpper : Tendsto (fun n ↦ ∑ _ : Fin (r+1),(d*C)*Real.sqrt (t n)) atTop (𝓝 0) := by
    have h := ht₀.sqrt.const_mul (d*C)
    simpa only [Real.sqrt_zero,mul_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ : Finset (Fin (r+1))) fun _ _ ↦ h)
  have hClose : Tendsto (fun n ↦ ∫ x,dist (U n x) (V n x) ∂ν n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun _ ↦ integral_nonneg fun _ ↦ dist_nonneg)) (Eventually.of_forall fun n ↦ ?_)
    calc
      _ ≤ ∫ x,∑ i : Fin (r+1),D n x i ∂ν n := by
        refine integral_mono (hI n) (integrable_finsetSum _ fun i _ ↦ hDi n i) (fun x ↦ ?_)
        refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ show 0≤D n x i from dist_nonneg)).mpr fun i ↦ ?_
        exact Finset.single_le_sum (f:=fun j ↦ D n x j) (fun j _ ↦ dist_nonneg) (Finset.mem_univ i)
      _ = ∑ i : Fin (r+1),∫ x,D n x i ∂ν n := integral_finsetSum _ (fun i _ ↦ hDi n i)
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ hStep n i)
  exact tendsto_integral_norm_compactReadout_sub_zero ν U V hU hV hI hClose g

end NHBandPoisson
