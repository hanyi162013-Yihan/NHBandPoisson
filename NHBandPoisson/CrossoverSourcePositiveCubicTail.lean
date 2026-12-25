module

public import NHBandPoisson.CrossoverSourcePositiveEnergyTightness
public import NHBandPoisson.CrossoverCriticalQuadraticCutoff
public import NHBandPoisson.GinibreClosedFrameIncrementBounds
public import NHBandPoisson.HermitianMatrixCongruence

/-! On the actual normalized positive reference the full-ring cubic
Taylor error of the three neighboring increments vanishes in probability. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

private theorem frobeniusSq_hermitianMatrixOfCoordinates_scale {k : ℕ}
    (W : ℝ) (hW : 0 ≤ W) (x : HermitianMatrixCoordinates k) :
    ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (Real.sqrt W • x)) =
      W * ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates x) := by
  let T := hermitianMatrixOfCoordinatesLinear k
  change ginibreComplexFrobeniusSq (T (Real.sqrt W • x)) = W * ginibreComplexFrobeniusSq (T x)
  rw [map_smul]
  simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg W),
    mul_pow,Real.sq_sqrt hW,Finset.mul_sum]

set_option maxHeartbeats 8700000 in
theorem tendsto_measureReal_crossoverSourcePositive_cubicTail
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let s (n : ℕ) (x : U[k+1,l n]) (i : Fin (l n+1)) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)
    let e (n : ℕ) := finRotate (l n+1)
    Tendsto (fun n ↦ (μ n).real {x | (∃ i, η < s n x i) ∨
      ε < ∑ i, (s n x i + s n x (e n i) + s n x ((e n).symm i))^3}) atTop (𝓝 0) := by
  intro μ s e
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  let d := (k+1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hq₀' : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  have hq₀'' : q₀ < 1 := by linarith
  let L (n : ℕ) := l n+1
  let v (n : ℕ) := crossoverScalarFilterVariance (L n) (crossoverScalarARWeight (q n) (L n))
  let B := |crossoverScalarInfiniteVariance q₀|+1
  have hB : 0 < B := by unfold B; positivity
  have hv := (tendsto_crossoverScalarAR_unpinned_covariance hδ hδ' hq₀ hq₀' q hQL
    (.of_forall fun n ↦ ⟨hq n,hBulk n⟩) l hL).1.abs.eventually_le_const (lt_add_of_pos_right _ zero_lt_one)
  let Y (n : ℕ) (x : U[k+1,l n]) := crossoverSourcePositiveStandardized (W n) (ginibreFrameQuadraticReadout x)
  let V (n : ℕ) (x : U[k+1,l n]) := ∑ i, crossoverSourcePositiveLocalProduct (q n) 0 0 (Y n x) i
  let G (n : ℕ) : Set U[k+1,l n] := {x | (1:ℝ) < ‖V n x‖/(l n+1 : ℝ)}
  have hG : Tendsto (fun n ↦ (μ n).real (G n)) atTop (𝓝 0) := by
    refine (tendsto_measureReal_crossoverSourcePositiveLocalAverage_gt q hq₀ hq₀'' hδ hδ' hq hBulk
      hQL l hL W hW hτ hRatio k hFin (fun _ ↦ Finset.univ) 0 0 zero_lt_one).congr fun n ↦ ?_
    let R := ginibreFrameQuadraticReadout (k := k) (n := l n)
    let E : Set (Fin (l n) → HermitianMatrixCoordinates (k+1)) := {x | (1:ℝ) < ‖∑ i, crossoverSourcePositiveLocalProduct (q n) 0 0
      (crossoverSourcePositiveStandardized (W n) x) i‖/(l n+1:ℝ)}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      ((((continuous_finsetSum _ fun i _ ↦ continuous_crossoverSourcePositiveLocalProduct (q n) 0 0 i).norm.div_const _).measurable).comp
        (measurable_crossoverSourcePositiveStandardized _ _ _))
    change ((μ n).map R).real E = (μ n).real (R ⁻¹' E)
    rw [measureReal_def,measureReal_def,Measure.map_apply measurable_ginibreFrameQuadraticReadout hE]
  let C := d*(τ+1)*(1+B*d)
  have hC : 0 < C := by unfold C; positivity
  let b := min η (ε/(27*C))
  have hb : 0 < b := lt_min hη (by positivity)
  let p := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)) : ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  have hClipping := tendsto_measureReal_crossoverQuadraticClippingBox_compl q hq₀ hq₀'' hδ hδ' hq hBulk
    hQL l hL W hW hWide hτ hRatio k hFin (div_pos hb hp)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa only [zero_add] using hClipping.add hG)
  filter_upwards [hv, hRatio.eventually_le_const (lt_add_of_pos_right τ zero_lt_one)] with n hvn hRat
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le (μ := μ n) _ _)
  intro x hx
  by_contra hbad
  have hcut : x ∈ ginibreFrameClippingBox (b/p) := by
    by_contra hn
    exact hbad (Or.inl hn)
  have hclose (i : Fin (L n)) : s n x i ≤ b := by
    refine (ginibreFrameCoordinateSize_le_clipping (div_nonneg hb.le hp.le) x hcut i).trans ?_
    have hp' : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)) : ℝ) ≤ p :=
      le_add_of_nonneg_right zero_le_one
    exact (mul_le_mul_of_nonneg_right hp' (div_nonneg hb.le hp.le)).trans_eq
      (by field_simp [hp.ne'])
  have hNV : ‖V n x‖/(l n+1 : ℝ) ≤ 1 := le_of_not_gt fun h ↦ hbad (Or.inr h)
  have hY (i : Fin (L n)) : (Y n x i).IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have he (i : Fin (L n)) : W n * (s n x i)^2 = (Y n x i * Y n x i).trace.re := by
    rw [ginibreFrameCoordinateSize_sq, ← frobeniusSq_hermitianMatrixOfCoordinates_scale (W n) (hW n).le,
      ginibreComplexFrobeniusSq_eq_trace_re]
    change ((Y n x i)ᴴ * Y n x i).trace.re = _
    rw [(hY i).eq]
  let m := (v n : ℂ) * (k+1 : ℕ)
  have hNorm : ‖m‖ ≤ B*d := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right hvn hd.le
  have hM : ∑ i, Y n x i * Y n x i = V n x + (L n : ℂ) • (m • (1:M[k+1])) := by
    unfold V
    simp only [crossoverSourcePositiveLocalProduct,crossoverAdjacentCovarianceMatrix,Fin.val_zero,pow_zero,
      Equiv.Perm.one_apply,ite_true,m,v,L,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,sub_add_cancel]
  have hEnergy : ∑ i, (s n x i)^2 ≤ C := by
    have hRatio' := (div_le_iff₀ (hW n)).mp hRat
    have hLn : 0 < (l n+1:ℝ) := by positivity
    apply le_of_mul_le_mul_right _ (hW n)
    rw [mul_comm (∑ i, (s n x i)^2),Finset.mul_sum]
    simp_rw [he, ← Complex.re_sum,← Matrix.trace_sum]
    refine (le_abs_self _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans ?_)
    have hV := (div_le_iff₀ hLn).mp hNV
    rw [one_mul] at hV
    have hS : ‖∑ i, Y n x i * Y n x i‖ ≤ (l n+1:ℝ)*(1+B*d) := by
      rw [hM]
      have hNm : ‖(L n : ℂ) • (m • (1:M[k+1]))‖ ≤ (l n+1:ℝ)*(B*d) := by
        rw [norm_smul,norm_smul,Complex.norm_natCast,norm_one,mul_one]
        simpa only [L,Nat.cast_add,Nat.cast_one] using mul_le_mul_of_nonneg_left hNorm hLn.le
      exact (norm_add_le _ _).trans ((add_le_add hV hNm).trans_eq (by ring))
    have hS' := mul_le_mul_of_nonneg_right hRatio' (by positivity : 0 ≤ 1+B*d)
    exact (mul_le_mul_of_nonneg_left (hS.trans hS') hd.le).trans_eq (by unfold C; ring)
  have hNo (i : Fin (L n)) : ¬ η < s n x i := not_lt_of_ge ((hclose i).trans (min_le_left _ _))
  have hCube (i : Fin (L n)) : (s n x i+s n x (e n i)+s n x ((e n).symm i))^3 ≤
      9*b*((s n x i)^2+(s n x (e n i))^2+(s n x ((e n).symm i))^2) := by
    let u := s n x i+s n x (e n i)+s n x ((e n).symm i)
    have hU : u ≤ 3*b := by unfold u; linarith only [hclose i,hclose (e n i),hclose ((e n).symm i)]
    have hSq : u^2 ≤ 3*((s n x i)^2+(s n x (e n i))^2+(s n x ((e n).symm i))^2) := by
      unfold u
      nlinarith only [sq_nonneg (s n x i-s n x (e n i)),sq_nonneg (s n x i-s n x ((e n).symm i)),
        sq_nonneg (s n x (e n i)-s n x ((e n).symm i))]
    have h := mul_le_mul hU hSq (sq_nonneg _) (by positivity : 0 ≤ 3*b)
    exact (show u^3 = u*u^2 by ring).le.trans (h.trans_eq (by ring))
  have hSum : (∑ i, (s n x i+s n x (e n i)+s n x ((e n).symm i))^3) ≤ ε := by
    refine (Finset.sum_le_sum fun i _ ↦ hCube i).trans ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [show (∑ i, (s n x (e n i))^2) = ∑ i, (s n x i)^2 from Equiv.sum_comp (e n) (fun i ↦ (s n x i)^2),
      show (∑ i, (s n x ((e n).symm i))^2) = ∑ i, (s n x i)^2 from Equiv.sum_comp (e n).symm (fun i ↦ (s n x i)^2)]
    calc
      _ ≤ 9*b*(C+C+C) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hEnergy hEnergy) hEnergy) (by positivity)
      _ = 27*C*b := by ring
      _ ≤ ε := by
        exact (mul_le_mul_of_nonneg_left (min_le_right η (ε/(27*C))) (by positivity)).trans_eq
          (by field_simp [hC.ne'])
  exact hx.elim (fun ⟨i,hi⟩ ↦ hNo i hi) (not_lt_of_ge hSum)

end NHBandPoisson
