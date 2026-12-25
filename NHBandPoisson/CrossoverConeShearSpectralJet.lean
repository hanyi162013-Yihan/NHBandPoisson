module

public import NHBandPoisson.CrossoverCholeskyEulerAxes
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The logarithmic eigenvalue jets along the two real Cholesky shear
directions are determined by their affected two-dimensional block. -/

@[expose] public noncomputable section

open Filter Polynomial
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def crossoverConeShearTrace (a b u : ℝ) : ℝ := a+b+b*u/2

def crossoverConeShearDiscriminant (a b u : ℝ) : ℝ := crossoverConeShearTrace a b u^2-4*a*b

/-- The lower eigenvalue branch as a function of the squared shear
parameter. -/
def crossoverConeShearLowerEigenvalue (a b u : ℝ) : ℝ :=
  (crossoverConeShearTrace a b u-Real.sqrt (crossoverConeShearDiscriminant a b u))/2

/-- The upper eigenvalue branch as a function of the squared shear
parameter. -/
def crossoverConeShearUpperEigenvalue (a b u : ℝ) : ℝ :=
  (crossoverConeShearTrace a b u+Real.sqrt (crossoverConeShearDiscriminant a b u))/2

theorem crossoverConeShearEigenvalues_zero {a b : ℝ} (hab : a≤b) :
    crossoverConeShearLowerEigenvalue a b 0=a ∧ crossoverConeShearUpperEigenvalue a b 0=b := by
  have hD : crossoverConeShearDiscriminant a b 0=(b-a)^2 := by unfold crossoverConeShearDiscriminant crossoverConeShearTrace; ring
  have hT : crossoverConeShearTrace a b 0=a+b := by unfold crossoverConeShearTrace; ring
  unfold crossoverConeShearLowerEigenvalue crossoverConeShearUpperEigenvalue
  rw [hD,hT,Real.sqrt_sq (sub_nonneg.mpr hab)]
  constructor <;> ring

theorem crossoverCholeskyShearAxisEntry_normSq (d : Fin 2) (t : ℝ) :
    Complex.normSq (crossoverCholeskyShearAxisEntry d t)=t^2/2 := by
  have h₂ : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases d <;>
    simp [crossoverCholeskyShearAxisEntry,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

/-- The principal block on the two indices affected by a Cholesky shear
at a positive diagonal point with entries `a` and `b`. -/
def crossoverConeCholeskyShearBlock (a b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a:ℂ),(Real.sqrt (a*b):ℂ)*star z;
    (Real.sqrt (a*b):ℂ)*z,(b*(1+Complex.normSq z):ℝ)]

theorem crossoverConeCholeskyShearBlock_charpoly {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (d : Fin 2) (t : ℝ) :
    (crossoverConeCholeskyShearBlock a b (crossoverCholeskyShearAxisEntry d t)).charpoly =
      X^2 - C (crossoverConeShearTrace a b (t^2):ℂ)*X+C (↑(a*b:ℝ):ℂ) := by
  let z := crossoverCholeskyShearAxisEntry d t
  let B := crossoverConeCholeskyShearBlock a b z
  have htrace : B.trace=(crossoverConeShearTrace a b (t^2):ℂ) := by
    simp only [B,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,crossoverConeCholeskyShearBlock,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      z,crossoverCholeskyShearAxisEntry_normSq,crossoverConeShearTrace]
    push_cast
    ring
  have hdet : B.det=(a*b:ℝ) := by
    have hz : star z*z=(Complex.normSq z:ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj z
    have hs : (Real.sqrt (a*b):ℂ)^2=(a*b:ℝ) := by
      exact_mod_cast Real.sq_sqrt (mul_nonneg ha hb)
    rw [Matrix.det_fin_two]
    simp only [B,crossoverConeCholeskyShearBlock,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc
      _ = (a:ℂ)*(b*(1+Complex.normSq z):ℝ)-(Real.sqrt (a*b):ℂ)^2*(star z*z) := by ring
      _ = _ := by rw [hs,hz]; push_cast; ring
  change B.charpoly=_
  rw [Matrix.charpoly_fin_two,htrace,hdet]

theorem crossoverConeCholeskyShearBlock_charpoly_factor {a b : ℝ} (ha : 0<a) (hab : a<b)
    (d : Fin 2) (t : ℝ) :
    (crossoverConeCholeskyShearBlock a b (crossoverCholeskyShearAxisEntry d t)).charpoly =
      (X-C (crossoverConeShearLowerEigenvalue a b (t^2):ℂ)) *
      (X-C (crossoverConeShearUpperEigenvalue a b (t^2):ℂ)) := by
  have hb : 0<b := ha.trans hab
  let u := t^2
  let τ := crossoverConeShearTrace a b u
  have hdisc : 0≤crossoverConeShearDiscriminant a b u := by
    have hτ : a+b≤τ := by dsimp [τ,crossoverConeShearTrace,u]; nlinarith [mul_nonneg hb.le (sq_nonneg t)]
    have hSq : (a+b)^2≤τ^2 := sq_le_sq' (by linarith) hτ
    change 0≤τ^2-4*a*b
    nlinarith [sq_nonneg (a-b)]
  have hs : crossoverConeShearLowerEigenvalue a b u+crossoverConeShearUpperEigenvalue a b u=τ := by
    unfold crossoverConeShearLowerEigenvalue crossoverConeShearUpperEigenvalue τ
    ring
  have hp : crossoverConeShearLowerEigenvalue a b u*crossoverConeShearUpperEigenvalue a b u=a*b := by
    unfold crossoverConeShearLowerEigenvalue crossoverConeShearUpperEigenvalue
    nlinarith only [Real.sq_sqrt hdisc,show crossoverConeShearDiscriminant a b u=τ^2-4*a*b from rfl]
  rw [crossoverConeCholeskyShearBlock_charpoly ha.le hb.le]
  change _=(X-C (crossoverConeShearLowerEigenvalue a b u:ℂ))*
    (X-C (crossoverConeShearUpperEigenvalue a b u:ℂ))
  have hs' := congrArg (fun v : ℝ ↦ C (v:ℂ)) hs
  have hp' := congrArg (fun v : ℝ ↦ C (v:ℂ)) hp
  simp only [Complex.ofReal_add,map_add] at hs'
  rw [Complex.ofReal_mul,map_mul] at hp'
  rw [← hs',← hp']
  ring

private theorem crossoverConeShearTrace_hasDerivAt (a b u : ℝ) :
    HasDerivAt (crossoverConeShearTrace a b) (b/2) u := by
  unfold crossoverConeShearTrace
  simpa only [mul_one] using (((hasDerivAt_id' u).const_mul b).div_const 2).const_add (a+b)

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_log_crossoverConeShearEigenvalues_zero {a b : ℝ} (ha : 0<a) (hab : a<b) :
    HasDerivAt (fun u ↦ Real.log (crossoverConeShearLowerEigenvalue a b u))
      (b/(2*(a-b))) 0 ∧
    HasDerivAt (fun u ↦ Real.log (crossoverConeShearUpperEigenvalue a b u))
      (b/(2*(b-a))) 0 := by
  have hb : 0<b := ha.trans hab
  have hgap : 0<b-a := sub_pos.mpr hab
  have hdisc : crossoverConeShearDiscriminant a b 0=(b-a)^2 := by unfold crossoverConeShearDiscriminant crossoverConeShearTrace; ring
  have hroot : Real.sqrt (crossoverConeShearDiscriminant a b 0)=b-a := by rw [hdisc,Real.sqrt_sq hgap.le]
  have hτ : crossoverConeShearTrace a b 0=a+b := by unfold crossoverConeShearTrace; ring
  have hD : HasDerivAt (crossoverConeShearDiscriminant a b) ((a+b)*b) 0 := by
    have hd := ((crossoverConeShearTrace_hasDerivAt a b 0).fun_pow 2).sub_const (4*a*b)
    change HasDerivAt (crossoverConeShearDiscriminant a b) _ 0 at hd
    rw [hτ] at hd
    convert hd using 1
    norm_num
    ring
  have hS : HasDerivAt (fun u ↦ Real.sqrt (crossoverConeShearDiscriminant a b u))
      ((1/(2*(b-a)))*((a+b)*b)) 0 := by
    have h := (Real.hasDerivAt_sqrt (x:=crossoverConeShearDiscriminant a b 0)
      (by rw [hdisc]; positivity)).comp 0 hD
    rw [hroot] at h
    exact h
  have he := crossoverConeShearEigenvalues_zero hab.le
  have hL : HasDerivAt (crossoverConeShearLowerEigenvalue a b)
      ((b/2-(1/(2*(b-a)))*((a+b)*b))/2) 0 := by
    unfold crossoverConeShearLowerEigenvalue
    exact ((crossoverConeShearTrace_hasDerivAt a b 0).sub hS).div_const 2
  have hU : HasDerivAt (crossoverConeShearUpperEigenvalue a b)
      ((b/2+(1/(2*(b-a)))*((a+b)*b))/2) 0 := by
    unfold crossoverConeShearUpperEigenvalue
    exact ((crossoverConeShearTrace_hasDerivAt a b 0).add hS).div_const 2
  constructor
  · have h := hL.log (show crossoverConeShearLowerEigenvalue a b 0≠0 by rw [he.1]; exact ha.ne')
    rw [he.1] at h
    convert h using 1
    field_simp [ha.ne',hgap.ne',sub_ne_zero.mpr hab.ne]
    ring
  · have h := hU.log (show crossoverConeShearUpperEigenvalue a b 0≠0 by rw [he.2]; exact hb.ne')
    rw [he.2] at h
    convert h using 1
    field_simp [hb.ne',hgap.ne']
    ring

theorem hasDerivAt_deriv_comp_sq_zero {f : ℝ → ℝ} {c : ℝ}
    (h : HasDerivAt f c 0) (hs : ContDiffAt ℝ 2 f 0) :
    HasDerivAt (deriv fun t : ℝ ↦ f (t ^ 2)) (2 * c) 0 := by
  have hs' := ((hs.derivWithin (m := 1) le_rfl).differentiableAt_one).hasDerivAt
  have hSq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hSq₀ : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa only [mul_zero] using hSq 0
  have hd : HasDerivAt (fun t : ℝ ↦ deriv f (t ^ 2)) 0 0 := by
    have he := hs'.comp_of_eq 0 hSq₀ (by norm_num)
    rw [mul_zero] at he
    exact he
  have he : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul 2
  have hde : HasDerivAt (fun t : ℝ ↦ deriv f (t ^ 2) * (2 * t)) (2 * c) 0 := by
    convert hd.mul he using 1
    simp [h.deriv, mul_comm]
  refine hde.congr_of_eventuallyEq ?_
  have hNear : ∀ᶠ u : ℝ in 𝓝 0, DifferentiableAt ℝ f u :=
    (hs.eventually (by norm_num)).mono fun _ hu ↦ hu.differentiableAt (by norm_num)
  have hLim : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hSq₀.continuousAt.tendsto
  filter_upwards [hLim.eventually hNear] with t ht
  exact (ht.hasDerivAt.comp_of_eq t (hSq t) rfl).deriv

theorem contDiffAt_log_crossoverConeShearEigenvalues_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiffAt ℝ 2 (fun u ↦ Real.log (crossoverConeShearLowerEigenvalue a b u)) 0 ∧
      ContDiffAt ℝ 2 (fun u ↦ Real.log (crossoverConeShearUpperEigenvalue a b u)) 0 := by
  have hd : crossoverConeShearDiscriminant a b 0 ≠ 0 := by
    have h : crossoverConeShearDiscriminant a b 0 = (b - a) ^ 2 := by
      unfold crossoverConeShearDiscriminant crossoverConeShearTrace
      ring
    rw [h]
    exact pow_ne_zero _ (sub_ne_zero.mpr hab.ne')
  have hτ : ContDiffAt ℝ 2 (crossoverConeShearTrace a b) 0 := by
    unfold crossoverConeShearTrace
    fun_prop
  have hD : ContDiffAt ℝ 2 (crossoverConeShearDiscriminant a b) 0 := by
    exact (hτ.pow 2).sub contDiffAt_const
  have hS := hD.sqrt hd
  obtain ⟨hL, hU⟩ := crossoverConeShearEigenvalues_zero hab.le
  have hL' : crossoverConeShearLowerEigenvalue a b 0 ≠ 0 := by rw [hL]; exact ha.ne'
  have hU' : crossoverConeShearUpperEigenvalue a b 0 ≠ 0 := by rw [hU]; exact (ha.trans hab).ne'
  have hLc : ContDiffAt ℝ 2 (crossoverConeShearLowerEigenvalue a b) 0 := (hτ.sub hS).div_const 2
  have hUc : ContDiffAt ℝ 2 (crossoverConeShearUpperEigenvalue a b) 0 := (hτ.add hS).div_const 2
  exact ⟨hLc.log hL',hUc.log hU'⟩

theorem hasDerivAt_log_crossoverConeShearEigenvalues_second {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    HasDerivAt (deriv fun t : ℝ ↦ Real.log (crossoverConeShearLowerEigenvalue a b (t ^ 2)))
      (b / (a - b)) 0 ∧
    HasDerivAt (deriv fun t : ℝ ↦ Real.log (crossoverConeShearUpperEigenvalue a b (t ^ 2)))
      (b / (b - a)) 0 := by
  obtain ⟨hLc,hUc⟩ := contDiffAt_log_crossoverConeShearEigenvalues_zero ha hab
  obtain ⟨hl, hu⟩ := hasDerivAt_log_crossoverConeShearEigenvalues_zero ha hab
  constructor
  · convert hasDerivAt_deriv_comp_sq_zero hl hLc using 1
    field_simp
  · convert hasDerivAt_deriv_comp_sq_zero hu hUc using 1
    field_simp

/-- The Gram matrix after a Cholesky Gaussian increment along a shear axis,
starting from a diagonal Cholesky factor. -/
def crossoverConeDiagonalShearGram {k : ℕ} (x : Fin k → ℝ)
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  let A := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
  let B := A * crossoverCholeskyGaussianIncrement (Pi.single (crossoverCholeskyShearAxisLabel p d) t)
  B * Bᴴ

theorem crossoverConeDiagonalShearGram_apply {k : ℕ} (x : Fin k → ℝ)
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) (i j : Fin k) :
    let z := crossoverCholeskyShearAxisEntry d t
    crossoverConeDiagonalShearGram x p d t i j =
      (Real.exp (x i / 2) : ℂ) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) + Matrix.single p.2.val p.1 z +
          Matrix.single p.1 p.2.val (star z) +
          Matrix.single p.2.val p.2.val (Complex.normSq z : ℂ)) i j *
        (Real.exp (x j / 2) : ℂ) := by
  intro z
  let A := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
  let S := Matrix.single p.2.val p.1 z
  have hA : Aᴴ = A := by
    dsimp only [A]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext a
    exact Complex.conj_ofReal (Real.exp (x a / 2))
  have hSS : S * Sᴴ = Matrix.single p.2.val p.2.val (Complex.normSq z : ℂ) := by
    simp only [S, Matrix.conjTranspose_single, Matrix.single_mul_single_same, Complex.star_def,
      Complex.mul_conj]
  have hExpand : (1 + S) * (1 + S)ᴴ = 1 + S + Sᴴ + S * Sᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, mul_add, add_mul, add_mul]
    simp only [mul_one, one_mul, add_assoc]
  unfold crossoverConeDiagonalShearGram
  rw [crossoverCholeskyGaussianIncrement_shear_axis]
  change ((A * (1 + S) * (A * (1 + S))ᴴ : Matrix (Fin k) (Fin k) ℂ) i j) = _
  rw [Matrix.conjTranspose_mul, hA, ← Matrix.mul_assoc _ _ A, Matrix.mul_assoc A (1 + S), hExpand, hSS]
  simp only [A, S, Matrix.conjTranspose_single, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem crossoverConeDiagonalShearGram_submatrix {k : ℕ} (x : Fin k → ℝ)
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) :
    (crossoverConeDiagonalShearGram x p d t).submatrix ![p.1, p.2.val] ![p.1, p.2.val] =
      crossoverConeCholeskyShearBlock (Real.exp (x p.1)) (Real.exp (x p.2.val))
        (crossoverCholeskyShearAxisEntry d t) := by
  have hne := p.2.property.ne
  have hExp (i j : Fin k) : Real.sqrt (Real.exp (x i) * Real.exp (x j)) =
      Real.exp (x i / 2) * Real.exp (x j / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hSq (i : Fin k) : (Real.exp (x i / 2) : ℂ) * (Real.exp (x i / 2) : ℂ) =
      (Real.exp (x i) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [-Complex.ofReal_exp, Matrix.submatrix_apply, crossoverConeDiagonalShearGram_apply,
      crossoverConeCholeskyShearBlock, hne, hne.symm, hExp, Matrix.single,
      Complex.ofReal_mul, Complex.ofReal_add]
  · exact hSq p.1
  · ring
  · ring
  · rw [← hSq p.2.val]
    ring

end NHBandPoisson
