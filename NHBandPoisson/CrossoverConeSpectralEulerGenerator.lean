module

public import NHBandPoisson.CrossoverConeRadialGeneratorDrift
public import NHBandPoisson.CrossoverConeShearSpectralJet

/-! Summing the diagonal and shear jets at a simple-spectrum point gives
the logarithmic radial generator. -/

@[expose] public noncomputable section

open Function Filter
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "V[" k "]" => Fin k → ℝ

/-- The second derivative of a diagonal spectral test for one real
or imaginary Cholesky shear direction. -/
def crossoverConeShearSpectralJet {k : ℕ} (x g : V[k]) (p : FlagLowerEntry k) : ℝ :=
  Real.exp (x p.2.val) / (Real.exp (x p.1) - Real.exp (x p.2.val)) * (g p.1 - g p.2.val)

private theorem sum_flagLowerEntry {k : ℕ} (F : Fin k → Fin k → ℝ) :
    (∑ p : FlagLowerEntry k, F p.1 p.2.val) = ∑ i, ∑ j ∈ Finset.Ioi i, F i j := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  exact Finset.sum_subtype _ (fun _ ↦ Finset.mem_Ioi) _

private theorem sum_cone_shear_drift {k : ℕ} {x : V[k]} (hx : StrictMono x) (g : V[k]) :
    (∑ p, crossoverConeShearSpectralJet x g p) =
      ∑ i,
        ((∑ j ∈ Finset.Ioi i, Real.exp (x j) / (Real.exp (x i) - Real.exp (x j))) +
          ∑ j ∈ Finset.Iio i, Real.exp (x i) / (Real.exp (x i) - Real.exp (x j))) * g i := by
  unfold crossoverConeShearSpectralJet
  let w (i j : Fin k) := Real.exp (x j) / (Real.exp (x i) - Real.exp (x j))
  let u (i j : Fin k) := Real.exp (x i) / (Real.exp (x i) - Real.exp (x j))
  rw [sum_flagLowerEntry (fun i j ↦ w i j * (g i - g j))]
  change (∑ i, ∑ j ∈ Finset.Ioi i, w i j * (g i - g j)) =
    ∑ i, ((∑ j ∈ Finset.Ioi i, w i j) + ∑ j ∈ Finset.Iio i, u i j) * g i
  simp_rw [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hswap : (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, w i j * g j) =
      ∑ j : Fin k, ∑ i ∈ Finset.Iio j, w i j * g j := by
    have hAbove (i : Fin k) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext j; simp
    have hBelow (j : Fin k) : Finset.Iio j = Finset.univ.filter (· < j) := by ext i; simp
    simp_rw [hAbove, hBelow, Finset.sum_filter]
    exact Finset.sum_comm
  have hsign : -(∑ j : Fin k, ∑ i ∈ Finset.Iio j, w i j * g j) =
      ∑ j, ∑ i ∈ Finset.Iio j, u j i * g j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [w,u]
    have hij := Real.exp_lt_exp.mpr (hx (Finset.mem_Iio.mp hi))
    field_simp [sub_ne_zero.mpr hij.ne,sub_ne_zero.mpr hij.ne']
    ring
  rw [hswap, sub_eq_add_neg, hsign]
  simp_rw [← Finset.sum_mul]

/-- A Cholesky-coordinate jet whose diagonal and shear entries are the
logarithmic spectral derivatives evaluates to half the radial Laplacian. -/
theorem crossoverCholeskyEulerGenerator_eq_radialLaplacian_of_spectralJet {k : ℕ}
    (f : V[k] → ℝ) {x : V[k]} (hx : StrictMono x) (hf : ContDiffAt ℝ 2 f x)
    (a : E[k]) (Q : Matrix K[k] K[k] ℝ)
    (ha : ∀ i : Fin k, a (Sum.inl i) = deriv (fun t ↦ f (update x i t)) (x i))
    (hQ : ∀ i : Fin k, Q (Sum.inl i) (Sum.inl i) = deriv (deriv fun t ↦ f (update x i t)) (x i))
    (hShear : ∀ (p : FlagLowerEntry k) (d : Fin 2),
      Q (crossoverCholeskyShearAxisLabel p d) (crossoverCholeskyShearAxisLabel p d) =
        crossoverConeShearSpectralJet x (fun i ↦ deriv (fun t ↦ f (update x i t)) (x i)) p) :
    crossoverCholeskyEulerGenerator k a Q = (1 / 2 : ℝ) * crossoverConeRadialLaplacian f x := by
  let g (i : Fin k) := deriv (fun t ↦ f (update x i t)) (x i)
  let q (i : Fin k) := deriv (deriv fun t ↦ f (update x i t)) (x i)
  let c (i : Fin k) := ginibreWeylFrequencyCenter k - (i.val : ℝ)
  have hz (p : FlagLowerEntry k) :
      Q (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl p)) = crossoverConeShearSpectralJet x g p :=
    hShear p 0
  have ho (p : FlagLowerEntry k) :
      Q (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr p)) = crossoverConeShearSpectralJet x g p :=
    hShear p 1
  have hsum :
      crossoverCholeskyEulerGenerator k a Q =
        (1 / 2 : ℝ) * (∑ i, q i) + (∑ i, c i * g i) + ∑ p, crossoverConeShearSpectralJet x g p := by
    unfold crossoverCholeskyEulerGenerator
    simp only [Fintype.sum_sum_type, crossoverCholeskyFlowDivergence, zero_mul, add_zero,
      ha, hQ, hz, ho]
    change (1 / 2 : ℝ) *
      ((∑ i, (q i + 2 * c i * g i)) +
        ((∑ p, crossoverConeShearSpectralJet x g p) + ∑ p, crossoverConeShearSpectralJet x g p)) = _
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hsum, crossoverConeRadialLaplacian_eq_flat_add_spectral_drift f hx hf, sum_cone_shear_drift hx g]
  change (1 / 2 : ℝ) * (∑ i, q i) + _ + _ =
    (1 / 2 : ℝ) * (∑ i, q i) + ∑ i, crossoverConeSpectralWeylDrift x i * g i
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← crossoverConeCholeskySpectralDrift_eq_radial hx]
  unfold crossoverConeCholeskySpectralDrift c
  ring

end NHBandPoisson
