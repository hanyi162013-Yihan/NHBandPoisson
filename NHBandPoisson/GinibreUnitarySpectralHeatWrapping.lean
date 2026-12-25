module

public import NHBandPoisson.GinibreUnitaryHeatMomentDeterminant
public import NHBandPoisson.GinibreGaussianMomentPoisson
public import NHBandPoisson.GinibreGaussianFourierDeterminant
public import NHBandPoisson.GinibreDeterminantSeries

/-! Poisson summation of the moment columns gives the wrapped Gaussian
formula for the all-rank unitary spectral heat series. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators FourierTransform

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "c" => ginibreWeylFrequencyCenter k

def ginibreWeylHeatAngleLift (θ : F → ℝ) (z : F → ℤ) (i : F) : ℝ :=
  θ i-2*Real.pi*z i

def ginibreWeylHeatWrappedTerm (t : ℝ) (θ : F → ℝ) (z : F → ℤ) : ℂ :=
  let y := ginibreWeylHeatAngleLift θ z
  (∏ i : F, ginibreGaussianPhase (y i) c *
    (Real.exp (-(y i/Real.sqrt t)^2/2):ℂ)) *
      (Matrix.vandermonde fun i : F ↦ Complex.I*((y i/Real.sqrt t:ℝ):ℂ)).det

def ginibreWeylHeatWrappedScale (k : ℕ) (t : ℝ) : ℂ :=
  ∏ i : Fin k, ((Real.sqrt (2*Real.pi)/Real.sqrt t:ℝ):ℂ) *
    (((Real.sqrt t)⁻¹:ℝ):ℂ)^i.val

private theorem ginibreCircleFourier_realPhase (n : ℤ) (x : ℝ) :
    fourier n (x:A) = ginibreGaussianPhase x (n:ℝ) := by
  rw [fourier_coe_apply,ginibreGaussianPhase]
  congr 1
  push_cast
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ]

private theorem det_ginibreWeylHeatFourierLift (t : ℝ) (θ : F → ℝ) (z : F → ℤ) (ht : 0<t) :
    (Matrix.of fun i j : F ↦
      (𝓕 (ginibreShiftedGaussianFourierInput i.val t c (θ j))) (z j:ℝ)).det =
      ginibreWeylHeatWrappedScale k t * ginibreWeylHeatWrappedTerm t θ z := by
  let y := ginibreWeylHeatAngleLift θ z
  let r := Real.sqrt t
  let N : ℂ := (Real.sqrt (2*Real.pi)/r:ℝ)
  let L (i : F) : ℂ := N * ((r⁻¹:ℝ):ℂ)^i.val
  let P (i : F) := ginibreGaussianPhase (y i) c
  let G (i : F) := (Real.exp (-(y i/r)^2/2):ℂ)
  let X : Matrix F F ℂ := Matrix.of (fun i j : F ↦ ginibreGaussianFourierMoment i.val (y j/r))
  have hM : (Matrix.of fun i j : F ↦
      (𝓕 (ginibreShiftedGaussianFourierInput i.val t c (θ j))) (z j:ℝ)) =
      Matrix.diagonal L * X * Matrix.diagonal P := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      fourier_ginibreShiftedGaussianFourierInput _ _ _ _ _ ht]
    change L i * P j * ginibreGaussianFourierMoment i.val (y j/r) =
      L i * ginibreGaussianFourierMoment i.val (y j/r) * P j
    ac_rfl
  rw [hM,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  have hX : X.det = (∏ i : F, G i) *
      (Matrix.vandermonde fun i : F ↦ Complex.I*((y i/r:ℝ):ℂ)).det := by
    rw [← Matrix.det_transpose X]
    exact det_ginibreGaussianFourierMoment (fun i : F ↦ y i/r)
  rw [hX]
  unfold ginibreWeylHeatWrappedScale ginibreWeylHeatWrappedTerm
  change _ = (∏ i : F, L i) * ((∏ i : F, P i*G i) *
    (Matrix.vandermonde fun i : F ↦ Complex.I*((y i/r:ℝ):ℂ)).det)
  simp only [Finset.prod_mul_distrib]
  ac_rfl

theorem ginibreWeylHeatMomentMatrix_eq_tsum_fourier (t : ℝ) (ht : 0<t) (θ : F → ℝ) :
    ginibreWeylHeatMomentMatrix t (fun i : F ↦ (θ i:A)) =
      Matrix.of fun i j : F ↦ ∑' z : ℤ,
        (𝓕 (ginibreShiftedGaussianFourierInput i.val t c (θ j))) (z:ℝ) := by
  ext i j
  change (∑' z : ℤ, ((z:ℂ)-(c:ℂ))^i.val * (ginibreWeylHeatLatticeWeight t k z:ℂ) *
    fourier z (θ j:A)) = ∑' z : ℤ, (𝓕 (ginibreShiftedGaussianFourierInput i.val t c (θ j))) (z:ℝ)
  have he (z : ℤ) : ((z:ℂ)-(c:ℂ))^i.val * (ginibreWeylHeatLatticeWeight t k z:ℂ) *
      fourier z (θ j:A) = ginibreShiftedGaussianFourierInput i.val t c (θ j) (z:ℝ) := by
    rw [ginibreCircleFourier_realPhase,ginibreShiftedGaussianFourierInput,ginibreWeylHeatLatticeWeight]
    push_cast
    ac_rfl
  simp_rw [he]
  rw [tsum_ginibreGaussianMoment_poisson _ _ _ _ ht]
  simp_rw [fourier_ginibreShiftedGaussianFourierInput _ _ _ _ _ ht]

theorem ginibreUnitarySpectralHeat_wrapped (t : ℝ) (ht : 0<t) (θ : F → ℝ) :
    ((∏ i : F, (i.val.factorial : ℂ)) *
      (Matrix.vandermonde fun i ↦ (AddCircle.toCircle (θ i:A):ℂ)).det) *
      ginibreUnitarySpectralHeat k t (ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A))) =
      ((Real.exp (t*ginibreWeylZeroEnergy k/2):ℂ) * ginibreWeylHeatWrappedScale k t) *
        ∑' z : F → ℤ, ginibreWeylHeatWrappedTerm t θ z := by
  let K := ginibreWeylHeatMomentMatrix t (fun i : F ↦ (θ i:A))
  let f (i j : F) (z : ℤ) := (𝓕 (ginibreShiftedGaussianFourierInput i.val t c (θ j))) (z:ℝ)
  have hf (i j : F) : Summable (fun z : ℤ ↦ ‖f i j z‖) :=
    summable_norm_fourier_ginibreShiftedGaussianFourierInput i.val t c (θ j) ht
  have hK : K = Matrix.of fun i j : F ↦ ∑' z : ℤ, f i j z :=
    ginibreWeylHeatMomentMatrix_eq_tsum_fourier t ht θ
  have hD : K.det = ginibreWeylHeatWrappedScale k t *
      ∑' z : F → ℤ, ginibreWeylHeatWrappedTerm t θ z := by
    rw [hK,(det_ginibreMatrixOfColumnSeries f hf).2,← tsum_mul_left]
    exact tsum_congr (fun z ↦ det_ginibreWeylHeatFourierLift t θ z ht)
  rw [ginibreUnitarySpectralHeat_mul_vandermonde t ht]
  change (Real.exp (t*ginibreWeylZeroEnergy k/2):ℂ) * K.det = _
  rw [hD,mul_assoc]

end NHBandPoisson
