module

public import NHBandPoisson.GinibreAdjacentCoordinates
public import NHBandPoisson.GinibreEuclideanClip

/-! Adjacent local derivatives add with the expected quadratic cost on a cycle. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {J K : Type*} [Fintype J] [Fintype K]
local notation "V" => EuclideanSpace ℝ (J × K)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)

def ginibreAdjacentSum (e : Equiv.Perm J) (f : E → ℝ) (x : V) : ℝ :=
  ∑ i, f (ginibreAdjacentCoordinateMap e i x)

/-- Adjacent interactions on a specified set of retained edges. -/
def ginibreAdjacentSumOn (s : Finset J) (e : Equiv.Perm J) (f : E → ℝ) (x : V) : ℝ :=
  ∑ i ∈ s, f (ginibreAdjacentCoordinateMap e i x)

theorem contDiff_ginibreAdjacentSumOn (s : Finset J) (e : Equiv.Perm J)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (ginibreAdjacentSumOn s e f) := by
  unfold ginibreAdjacentSumOn
  exact ContDiff.sum fun i _ ↦ hf.comp (ginibreAdjacentCoordinateMap (K:=K) e i).contDiff

theorem contDiff_ginibreAdjacentSum (e : Equiv.Perm J) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (ginibreAdjacentSum e f) := by
  unfold ginibreAdjacentSum
  exact ContDiff.sum fun i _ ↦ hf.comp (ginibreAdjacentCoordinateMap (K:=K) e i).contDiff

theorem norm_fderiv_ginibreAdjacentSumOn_sq_le
    (S : Finset J) (e : Equiv.Perm J) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {T C : ℝ} (hT : 0<T) (hC : 0≤C)
    (hBound : ∀ x, ‖fderiv ℝ f x‖≤C*‖ginibreEuclideanClip T x‖^2) (x : V) :
    ‖fderiv ℝ (ginibreAdjacentSumOn S e f) x‖^2 ≤
      4*C^2*(Fintype.card (Fin 2 × K):ℝ)*∑ j, min ((x j)^4) ((2*T)^2*(x j)^2) := by
  let d := (Fintype.card (Fin 2 × K):ℝ)
  let p (j : J × K) := min ((x j)^4) ((2*T)^2*(x j)^2)
  let s := ∑ j, p j
  let a (i : J) := ‖ginibreEuclideanClip T (ginibreAdjacentCoordinateMap e i x)‖^2
  let b := 4*C^2*d*s
  let D := fderiv ℝ (ginibreAdjacentSumOn S e f) x
  have hP (j : J × K) : 0≤p j := le_min (by positivity) (by positivity)
  have hs : 0≤s := Finset.sum_nonneg fun j _ ↦ hP j
  have hb : 0≤b := by unfold b; positivity
  have ha (i : J) : 0≤a i := sq_nonneg _
  have hAp : (∑ i, (a i)^2)≤2*d*s := by
    have h (i : J) : (a i)^2≤d*∑ p' : Fin 2 × K, p (ginibreAdjacentCoordinateIndex e i p') := by
      unfold a p
      rw [← pow_mul]
      exact norm_ginibreEuclideanClip_pow_four_le hT _
    calc
      _ ≤ ∑ i, d*∑ p' : Fin 2 × K, p (ginibreAdjacentCoordinateIndex e i p') :=
        Finset.sum_le_sum fun i _ ↦ h i
      _ = _ := by rw [← Finset.mul_sum,sum_ginibreAdjacentCoordinateIndex]; unfold s; ring
  let L (i : J) : V →L[ℝ] ℝ :=
    (fderiv ℝ f (ginibreAdjacentCoordinateMap e i x)).comp (ginibreAdjacentCoordinateMap e i)
  have hDiff (i : J) : HasFDerivAt (fun y ↦ f (ginibreAdjacentCoordinateMap e i y)) (L i) x :=
    ((hf.differentiable (by norm_num) _).hasFDerivAt).comp x (ginibreAdjacentCoordinateMap e i).hasFDerivAt
  have hD : D=∑ i ∈ S, L i := (HasFDerivAt.fun_sum fun i (_ : i ∈ S) ↦ hDiff i).fderiv
  have hPoint (z : V) : ‖D z‖≤C*∑ i, a i*‖ginibreAdjacentCoordinateMap e i z‖ := by
    rw [hD,sum_apply,Finset.mul_sum]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ ↦ mul_nonneg hC (mul_nonneg (ha i) (norm_nonneg _))))
    change ‖fderiv ℝ f (ginibreAdjacentCoordinateMap e i x) (ginibreAdjacentCoordinateMap e i z)‖≤_
    exact ((fderiv ℝ f (ginibreAdjacentCoordinateMap e i x)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hBound _) (norm_nonneg _)).trans_eq (by ring))
  have hOp : ‖D‖≤Real.sqrt b := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg b)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hB := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
      (fun i ↦ ‖ginibreAdjacentCoordinateMap e i z‖)
    have h0 : 0≤C*∑ i, a i*‖ginibreAdjacentCoordinateMap e i z‖ :=
      mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (norm_nonneg _))
    calc
      _ ≤ (C*∑ i, a i*‖ginibreAdjacentCoordinateMap e i z‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hPoint z) 2
      _ ≤ C^2*((∑ i, a i^2)*(∑ i, ‖ginibreAdjacentCoordinateMap e i z‖^2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ ≤ C^2*((2*d*s)*(2*‖z‖^2)) := by
        rw [sum_ginibreAdjacentCoordinateMap_norm_sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAp (by positivity)) (sq_nonneg _)
      _ = _ := by rw [mul_pow,Real.sq_sqrt hb]; unfold b; ring
  change ‖D‖^2≤b
  exact (pow_le_pow_left₀ (norm_nonneg _) hOp 2).trans_eq (Real.sq_sqrt hb)

theorem norm_fderiv_ginibreAdjacentSum_sq_le
    (e : Equiv.Perm J) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {T C : ℝ} (hT : 0<T) (hC : 0≤C)
    (hBound : ∀ x, ‖fderiv ℝ f x‖≤C*‖ginibreEuclideanClip T x‖^2) (x : V) :
    ‖fderiv ℝ (ginibreAdjacentSum e f) x‖^2 ≤
      4*C^2*(Fintype.card (Fin 2 × K):ℝ)*∑ j, min ((x j)^4) ((2*T)^2*(x j)^2) := by
  exact norm_fderiv_ginibreAdjacentSumOn_sq_le Finset.univ e hf hT hC hBound x

end NHBandPoisson
