module

public import NHBandPoisson.GinibreOrbitalComplexIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A quadratic complex path through strictly ordered real source spectra gives the full HCIZ identity. -/

@[expose] public noncomputable section

open Matrix Filter Set Topology

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin n

def ginibreOrbitalExpComplexMatrix (a x : I → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j ↦ Complex.exp (x j*a i)

theorem det_ginibreOrbitalExpComplexMatrix_ofReal (a x : I → ℝ) :
    (ginibreOrbitalExpComplexMatrix (fun i ↦ (a i:ℂ)) (fun j ↦ (x j:ℂ))).det=
      ((ginibreOrbitalExpMatrix a x).det:ℂ) := by
  change _ = Complex.ofRealHom ((ginibreOrbitalExpMatrix a x).det)
  rw [RingHom.map_det Complex.ofRealHom]
  congr 1
  ext i j
  simp [ginibreOrbitalExpComplexMatrix,ginibreOrbitalExpMatrix,Complex.ofReal_exp,Complex.ofReal_mul]

theorem det_ginibreVandermonde_ofReal (a : I → ℝ) :
    (Matrix.vandermonde (fun i ↦ (a i:ℂ))).det=((Matrix.vandermonde a).det:ℂ) := by
  change _ = Complex.ofRealHom ((Matrix.vandermonde a).det)
  rw [RingHom.map_det Complex.ofRealHom]
  congr 1
  ext i j
  simp [Matrix.vandermonde_apply,Complex.ofReal_pow]

theorem ginibreOrbitalComplexHCIZ_ofReal (a x : I → ℝ) (ha : StrictMono a) (hx : StrictMono x) :
    ginibreOrbitalComplexIntegral (fun i ↦ (a i:ℂ)) (fun i ↦ (x i:ℂ)) *
        ((Matrix.vandermonde (fun i ↦ (a i:ℂ))).det*(Matrix.vandermonde (fun i ↦ (x i:ℂ))).det) =
      (∏ j : I, (j.val.factorial:ℂ)) *
        (ginibreOrbitalExpComplexMatrix (fun i ↦ (a i:ℂ)) (fun i ↦ (x i:ℂ))).det := by
  rw [ginibreOrbitalComplexIntegral_ofReal,det_ginibreVandermonde_ofReal,det_ginibreVandermonde_ofReal,
    det_ginibreOrbitalExpComplexMatrix_ofReal]
  have h := ginibreOrbitalRealIntegral_eq_det _ a x ha hx
  have hA := (ginibreVandermonde_det_pos a ha).ne'
  have hX := (ginibreVandermonde_det_pos x hx).ne'
  have hR :
      ginibreOrbitalRealIntegral a x*((Matrix.vandermonde a).det*(Matrix.vandermonde x).det) =
        (∏ j : I, (j.val.factorial:ℝ))*(ginibreOrbitalExpMatrix a x).det := by
    rw [h,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hA hX)]
  exact_mod_cast hR

def ginibreOrbitalComplexPath (a : I → ℂ) (t : ℂ) (i : I) : ℂ :=
  (i.val:ℂ)+t*((a i).im:ℂ)+t^2*((i.val:ℂ)-((a i).re:ℂ))

def ginibreOrbitalRealPath (a : I → ℂ) (t : ℝ) (i : I) : ℝ :=
  (i.val:ℝ)+t*(a i).im+t^2*((i.val:ℝ)-(a i).re)

def ginibreOrbitalComplexPathDerivative (a : I → ℂ) (t : ℂ) (i : I) : ℂ :=
  ((a i).im:ℂ)+2*t*((i.val:ℂ)-((a i).re:ℂ))

theorem hasDerivAt_ginibreOrbitalComplexPath (a : I → ℂ) (t : ℂ) (i : I) :
    HasDerivAt (fun s ↦ ginibreOrbitalComplexPath a s i) (ginibreOrbitalComplexPathDerivative a t i) t := by
  have h := ((((hasDerivAt_id t).mul_const ((a i).im:ℂ)).add
      ((hasDerivAt_pow 2 t).mul_const ((i.val:ℂ)-((a i).re:ℂ)))).const_add (i.val:ℂ))
  simpa [ginibreOrbitalComplexPath,ginibreOrbitalComplexPathDerivative,add_assoc] using h

theorem continuous_ginibreOrbitalComplexPathDerivative (a : I → ℂ) (i : I) :
    Continuous (fun t ↦ ginibreOrbitalComplexPathDerivative a t i) := by
  unfold ginibreOrbitalComplexPathDerivative
  fun_prop

theorem ginibreOrbitalComplexPath_I (a : I → ℂ) : ginibreOrbitalComplexPath a Complex.I=a := by
  funext i
  calc
    _ = ((a i).re:ℂ)+((a i).im:ℂ)*Complex.I := by
      rw [ginibreOrbitalComplexPath,Complex.I_sq]
      ring
    _ = _ := Complex.re_add_im _

theorem ginibreOrbitalComplexPath_ofReal (a : I → ℂ) (t : ℝ) :
    ginibreOrbitalComplexPath a t=fun i ↦ (ginibreOrbitalRealPath a t i:ℂ) := by
  funext i
  simp [ginibreOrbitalComplexPath,ginibreOrbitalRealPath,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub]

theorem eventually_strictMono_ginibreOrbitalRealPath (a : I → ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, StrictMono (ginibreOrbitalRealPath a t) := by
  have hC (i : I) : Continuous (fun t ↦ ginibreOrbitalRealPath a t i) := by
    unfold ginibreOrbitalRealPath
    fun_prop
  change ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : I, i<j → ginibreOrbitalRealPath a t i<ginibreOrbitalRealPath a t j
  refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
  by_cases hij : i<j
  · have h0 : ginibreOrbitalRealPath a 0 i<ginibreOrbitalRealPath a 0 j := by
      simpa [ginibreOrbitalRealPath] using (Nat.cast_lt.mpr hij : (i.val:ℝ)<(j.val:ℝ))
    exact ((hC i).continuousAt.eventually_lt (hC j).continuousAt h0).mono fun _ h _ ↦ h
  · exact Eventually.of_forall fun _ h ↦ (hij h).elim

private theorem differentiable_ginibreOrbitalDet_pencil (A : ℂ → Matrix I I ℂ)
    (hA : ∀ i j : I, Differentiable ℂ (fun t ↦ A t i j)) :
    Differentiable ℂ (fun t ↦ (A t).det) := by
  classical
  simp_rw [Matrix.det_apply']
  fun_prop

theorem ginibreOrbitalComplexHCIZ (a x : I → ℂ) :
    ginibreOrbitalComplexIntegral a x*((Matrix.vandermonde a).det*(Matrix.vandermonde x).det) =
      (∏ j : I, (j.val.factorial:ℂ))*(ginibreOrbitalExpComplexMatrix a x).det := by
  let A := ginibreOrbitalComplexPath a
  let X := ginibreOrbitalComplexPath x
  let f (t : ℂ) := ginibreOrbitalComplexIntegral (A t) (X t) *
    ((Matrix.vandermonde (A t)).det*(Matrix.vandermonde (X t)).det)
  let g (t : ℂ) := (∏ j : I, (j.val.factorial:ℂ))*(ginibreOrbitalExpComplexMatrix (A t) (X t)).det
  have hCoeff (z : I → ℂ) (i : I) : Differentiable ℂ (fun t ↦ ginibreOrbitalComplexPath z t i) :=
    fun t ↦ (hasDerivAt_ginibreOrbitalComplexPath z t i).differentiableAt
  have hInt : Differentiable ℂ (fun t ↦ ginibreOrbitalComplexIntegral (A t) (X t)) :=
    differentiable_ginibreOrbitalComplexIntegral_path _ _ _ _
      (hasDerivAt_ginibreOrbitalComplexPath a) (hasDerivAt_ginibreOrbitalComplexPath x)
      (continuous_ginibreOrbitalComplexPathDerivative a) (continuous_ginibreOrbitalComplexPathDerivative x)
  have hVan (z : I → ℂ) : Differentiable ℂ (fun t ↦ (Matrix.vandermonde (ginibreOrbitalComplexPath z t)).det) := by
    apply differentiable_ginibreOrbitalDet_pencil
    intro i j
    simp only [Matrix.vandermonde_apply]
    exact (hCoeff z i).pow _
  have hf : Differentiable ℂ f := hInt.mul ((hVan a).mul (hVan x))
  have hExp : Differentiable ℂ (fun t ↦ (ginibreOrbitalExpComplexMatrix (A t) (X t)).det) := by
    apply differentiable_ginibreOrbitalDet_pencil
    intro i j
    simp only [ginibreOrbitalExpComplexMatrix,Matrix.of_apply]
    exact ((hCoeff x j).mul (hCoeff a i)).cexp
  have hg : Differentiable ℂ g := (differentiable_const _).mul hExp
  have hReal : ∀ᶠ t : ℝ in 𝓝 0, f t=g t := by
    filter_upwards [eventually_strictMono_ginibreOrbitalRealPath a,eventually_strictMono_ginibreOrbitalRealPath x]
        with t ha hx
    dsimp only [f,g,A,X]
    rw [ginibreOrbitalComplexPath_ofReal,ginibreOrbitalComplexPath_ofReal]
    exact ginibreOrbitalComplexHCIZ_ofReal _ _ ha hx
  have hT : Tendsto (fun t : ℝ ↦ (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h := Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))
      exact (by simpa using h.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
      simpa using ht
  have hFreq : ∃ᶠ t in 𝓝[≠] (0:ℂ), f t=g t :=
    hT.frequently (hReal.filter_mono nhdsWithin_le_nhds).frequently
  have hEq := AnalyticOnNhd.eq_of_frequently_eq
    (fun t _ ↦ hf.analyticAt t) (fun t _ ↦ hg.analyticAt t) hFreq
  have hI := congrFun hEq Complex.I
  dsimp only [f,g,A,X] at hI
  rwa [ginibreOrbitalComplexPath_I,ginibreOrbitalComplexPath_I] at hI

end NHBandPoisson
