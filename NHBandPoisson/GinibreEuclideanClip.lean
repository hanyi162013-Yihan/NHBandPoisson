module

public import NHBandPoisson.OpenPathSmoothClipCoordinate
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! A coordinate cutoff that preserves signs and controls Euclidean derivatives. -/

@[expose] public noncomputable section

open WithLp
open scoped NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℝ I

def ginibreEuclideanClip (T : ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun i ↦ openPathSmoothClipCoordinate T (x i))

omit [Fintype I] in
@[simp] theorem ginibreEuclideanClip_apply (T : ℝ) (x : E) (i : I) :
    ginibreEuclideanClip T x i = openPathSmoothClipCoordinate T (x i) := rfl

omit [Fintype I] in
theorem ginibreEuclideanClip_neg (T : ℝ) (x : E) :
    ginibreEuclideanClip T (-x) = -ginibreEuclideanClip T x := by
  ext i
  simp only [ginibreEuclideanClip_apply,PiLp.neg_apply,openPathSmoothClipCoordinate_neg]

omit [Fintype I] in
theorem ginibreEuclideanClip_eq {T : ℝ} {x : E} (h : ∀ i, |x i|≤T) :
    ginibreEuclideanClip T x=x := by
  ext i
  exact openPathSmoothClipCoordinate_eq (h i)

theorem contDiff_ginibreEuclideanClip (T : ℝ) :
    ContDiff ℝ 1 (ginibreEuclideanClip (I:=I) T) := by
  apply contDiff_piLp'
  intro i
  exact (contDiff_openPathSmoothClipCoordinate T).comp (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff

theorem lipschitzWith_ginibreEuclideanClip {T : ℝ} (hT : 0<T) :
    LipschitzWith 1 (ginibreEuclideanClip (I:=I) T) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply,ginibreEuclideanClip_apply]
  rw [← sq_abs (openPathSmoothClipCoordinate T (x i)-openPathSmoothClipCoordinate T (y i)),
    ← sq_abs (x i-y i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_openPathSmoothClipCoordinate_sub_le hT _ _) 2

theorem norm_fderiv_ginibreEuclideanClip_le {T : ℝ} (hT : 0<T) (x : E) :
    ‖fderiv ℝ (ginibreEuclideanClip T) x‖≤1 := by
  exact_mod_cast norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_ginibreEuclideanClip (I:=I) hT)

theorem norm_ginibreEuclideanClip_le {T : ℝ} (hT : 0<T) (x : E) :
    ‖ginibreEuclideanClip T x‖≤2*T*Real.sqrt (Fintype.card I:ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : I, (2*T)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [ginibreEuclideanClip_apply,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_openPathSmoothClipCoordinate_le hT _).trans (min_le_right _ _)) 2
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem norm_ginibreEuclideanClip_pow_four_le {T : ℝ} (hT : 0<T) (x : E) :
    ‖ginibreEuclideanClip T x‖^4 ≤
      (Fintype.card I:ℝ)*∑ i, min ((x i)^4) ((2*T)^2*(x i)^2) := by
  have hLocal (i : I) :
      (ginibreEuclideanClip T x i)^4≤ min ((x i)^4) ((2*T)^2*(x i)^2) := by
    change (openPathSmoothClipCoordinate T (x i))^4≤_
    let y := openPathSmoothClipCoordinate T (x i)
    have h := abs_openPathSmoothClipCoordinate_le hT (x i)
    have hX : y^2 ≤ (x i)^2 := by
      rw [← sq_abs y,← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (min_le_left _ _)) 2
    have hB : y^2≤(2*T)^2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (min_le_right _ _)) 2
    refine le_min ?_ ?_
    · rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hX 2
    · rw [show y^4=y^2*y^2 by ring]
      exact mul_le_mul hB hX (sq_nonneg _) (sq_nonneg _)
  let c := ginibreEuclideanClip T x
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1:ℝ)) (fun i ↦ (c i)^2)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← pow_mul] at hCS
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,EuclideanSpace.real_norm_sq_eq]
  exact hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hLocal i) (by positivity))

end NHBandPoisson
