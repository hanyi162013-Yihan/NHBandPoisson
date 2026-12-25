module

public import NHBandPoisson.CrossoverSourceCompactOrbitalBound

/-! The orbital mark extends to a bounded continuous test on the
ambient path space and keeps its exact value on all sampled bridges. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)
local notation "P[" k "]" => C(unitInterval,E[k])

def crossoverSourceCompactOrbitalExponent {k : ℕ} (D : M[k]) (p : P[k]) : ℂ :=
  crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D (crossoverSourceCompactPathDecode p))

theorem continuous_crossoverSourceCompactOrbitalExponent {k : ℕ} (D : M[k]) :
    Continuous (crossoverSourceCompactOrbitalExponent D) := by
  have hDecode : Continuous (@crossoverSourceCompactPathDecode k) :=
    (⟨crossoverSourceCompactMatrixDecode k,(crossoverSourceCompactMatrixDecode k).continuous⟩ :
      C(E[k],M[k])).continuous_postcomp
  exact continuous_crossoverSourcePathIntegral.comp ((continuous_crossoverSourceCompactOrbitalReadout D).comp hDecode)

def crossoverSourceCompactOrbitalCap {k : ℕ} (D : M[k]) : ℝ :=
  (k:ℝ)*‖D‖^2*(‖crossoverSourceCompactMatrixDecode k‖*Real.sqrt k)^2

def crossoverSourceCompactOrbitalWeight {k : ℕ} (D : M[k]) : BoundedContinuousFunction P[k] ℂ := by
  let O := crossoverSourceCompactOrbitalExponent D
  let K := crossoverSourceCompactOrbitalCap D
  let A (p : P[k]) := ((min (O p).re K : ℝ):ℂ)+Complex.I*((O p).im:ℂ)
  let f (p : P[k]) := Complex.exp (A p)
  have hO : Continuous O := continuous_crossoverSourceCompactOrbitalExponent D
  have hA : Continuous A := (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hO).min continuous_const)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hO)))
  refine BoundedContinuousFunction.ofNormedAddCommGroup f (Complex.continuous_exp.comp hA) (Real.exp K) ?_
  intro p
  unfold f A
  rw [Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self,add_zero]
  exact Real.exp_le_exp.mpr (min_le_right _ _)

theorem crossoverSourceCompactOrbitalWeight_eq_exp {k : ℕ} (D : M[k]) (p : P[k])
    (h : (crossoverSourceCompactOrbitalExponent D p).re≤crossoverSourceCompactOrbitalCap D) :
    crossoverSourceCompactOrbitalWeight D p=Complex.exp (crossoverSourceCompactOrbitalExponent D p) := by
  let z := crossoverSourceCompactOrbitalExponent D p
  change Complex.exp ((↑(min z.re (crossoverSourceCompactOrbitalCap D)):ℂ)+Complex.I*(z.im:ℂ))=Complex.exp z
  rw [min_eq_left h]
  exact congrArg Complex.exp (by rw [mul_comm Complex.I]; exact Complex.re_add_im z)

theorem crossoverSourceCompactOrbitalWeight_eq_exp_of_interpolated {k : ℕ} (D : M[k]) (l : ℕ)
    (x : Fin (l+1)→G[k]) :
    crossoverSourceCompactOrbitalWeight D (crossoverCompactBridgeInterpolatedPath l x)=
      Complex.exp (crossoverSourceCompactOrbitalExponent D (crossoverCompactBridgeInterpolatedPath l x)) := by
  apply crossoverSourceCompactOrbitalWeight_eq_exp
  exact (Complex.re_le_norm _).trans (norm_crossoverSourceCompactOrbitalIntegral_interpolated_le D l x)

set_option maxHeartbeats 8500000 in
theorem norm_crossoverSourceCompactOrbitalIntegral_le_of_norm {k : ℕ}
    (D : M[k]) (u : C(unitInterval,M[k])) {B : ℝ} (hU : ∀ s,‖u s‖≤B) :
    ‖crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D u)‖≤(k:ℝ)*‖D‖^2*B^2 := by
  have hB : 0≤B := (norm_nonneg _).trans (hU (0:unitInterval))
  have hPoint (s : unitInterval) : ‖(crossoverSourceCompactOrbitalReadout D u) s‖≤(k:ℝ)*‖D‖^2*B^2 := by
    change ‖((u s)ᴴ*D*u s*Dᴴ).trace‖≤_
    have hTrace (A : M[k]) : ‖A.trace‖≤(k:ℝ)*‖A‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun i _ ↦ norm_entry_le_ginibreL2OperatorNorm A i i)).trans_eq
        (by simp [nsmul_eq_mul])
    have hU' : ‖(u s)ᴴ‖≤B := by simpa only [Matrix.l2_opNorm_conjTranspose] using hU s
    have h₁ := (norm_mul_le ((u s)ᴴ) D).trans (mul_le_mul_of_nonneg_right hU' (norm_nonneg D))
    have h₂ := (norm_mul_le ((u s)ᴴ*D) (u s)).trans (mul_le_mul h₁ (hU s) (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
    have h₃ := (norm_mul_le ((u s)ᴴ*D*u s) Dᴴ).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg Dᴴ))
    rw [Matrix.l2_opNorm_conjTranspose] at h₃
    exact (hTrace _).trans ((mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg k)).trans_eq (by ring))
  let p₀ : ℝ→unitInterval := projIcc 0 1 zero_le_one
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ (crossoverSourceCompactOrbitalReadout D u) (p₀ s)) (a := 0) (b := 1)
    (fun s _ ↦ hPoint (p₀ s))
  unfold crossoverSourcePathIntegral
  simpa only [sub_zero,abs_one,mul_one] using hI

theorem norm_crossoverSourceCompactOrbitalExponent_le_of_norm {k : ℕ} (D : M[k]) (p : P[k])
    (h : ∀ s, ‖p s‖≤Real.sqrt (k:ℝ)) :
    ‖crossoverSourceCompactOrbitalExponent D p‖≤crossoverSourceCompactOrbitalCap D := by
  let u := crossoverSourceCompactPathDecode p
  let B := ‖crossoverSourceCompactMatrixDecode k‖*Real.sqrt (k:ℝ)
  have hU (s : unitInterval) : ‖u s‖≤B :=
    ((crossoverSourceCompactMatrixDecode k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h s) (norm_nonneg _))
  exact norm_crossoverSourceCompactOrbitalIntegral_le_of_norm D u hU

theorem crossoverSourceCompactOrbitalWeight_eq_exp_of_unitary_path {k : ℕ} (D : M[k]) (p : P[k])
    (h : ∀ s,p s∈range (crossoverCompactUnitaryEmbedding (k := k))) :
    crossoverSourceCompactOrbitalWeight D p=Complex.exp (crossoverSourceCompactOrbitalExponent D p) := by
  apply crossoverSourceCompactOrbitalWeight_eq_exp
  refine (Complex.re_le_norm _).trans (norm_crossoverSourceCompactOrbitalExponent_le_of_norm D p ?_)
  intro s
  obtain ⟨v,hv⟩ := h s
  rw [← hv,norm_crossoverCompactUnitaryEmbedding]

end NHBandPoisson
