module

public import NHBandPoisson.GinibreFlatCompactNormalization

/-! The flat compact normalization has the explicit Gaussian prefactor. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def ginibreFlatCompactVolumeConstant (k : ℕ) : ℝ :=
  Real.exp (ginibreFlatLogFactorialConstant k-(k:ℝ)*((k:ℝ)+1)/2*Real.log (2*Real.pi))

def ginibreFlatCompactGaussianPrefactor (n L k : ℕ) : ℝ :=
  (L:ℝ)^((k:ℝ)^2/2)*
    (ginibreFlatCompactVolumeConstant k*(2*Real.pi/(n:ℝ))^((k:ℝ)^2/2))^(L-1)

private theorem ginibreFlatCompactGaussianPrefactor_pos
    {n L : ℕ} (hn : 0<n) (hL : 0<L) (k : ℕ) :
    0<ginibreFlatCompactGaussianPrefactor n L k := by
  unfold ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant
  positivity

theorem log_ginibreFlatCompactGaussianPrefactor
    {n L : ℕ} (hn : 0<n) (hL : 0<L) (k : ℕ) :
    Real.log (ginibreFlatCompactGaussianPrefactor n L k) =
      (k:ℝ)^2/2*Real.log L+
        ((L:ℝ)-1)*(ginibreFlatLogFactorialConstant k-
          (k:ℝ)^2/2*Real.log n-(k:ℝ)*Real.log (2*Real.pi)/2) := by
  have hL₀ : (0:ℝ)<L := by exact_mod_cast hL
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  unfold ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hL₀,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_rpow (by positivity),
    Real.log_div (by positivity) hn₀.ne',Nat.cast_sub (by omega),Nat.cast_one]
  ring

theorem exists_ginibreFlatCompactNormalization_error (n l k : ℕ) (hn : 0<n) :
    ∃ e : ℝ, |e|≤(k:ℝ)*((k:ℝ)^2+1)*((l+1:ℕ):ℝ)/(n:ℝ) ∧
      ginibreFlatCompactNormalization (l+1) k n =
        ((ginibreFlatCompactGaussianPrefactor n (l+1) k*Real.exp e:ℝ):ℂ) := by
  let L := l+1
  let Z := ginibreFlatCompactFactorialRatio n L k
  let G := ginibreFlatCompactGaussianPrefactor n L k
  let e := Real.log Z-Real.log G
  refine ⟨e,?_,?_⟩
  · unfold e Z G
    rw [log_ginibreFlatCompactGaussianPrefactor hn (Nat.succ_pos l)]
    exact abs_ginibreFlatCompactFactorialRatio_log_error hn (Nat.succ_pos l) k
  have hZ : 0<Z := by
    unfold Z ginibreFlatCompactFactorialRatio
    exact div_pos (ginibreFlatFactorialMoment_pos _ _)
      (mul_pos (pow_pos (by positivity) _) (pow_pos (ginibreFlatFactorialMoment_pos _ _) _))
  have hG : 0<G := ginibreFlatCompactGaussianPrefactor_pos hn (Nat.succ_pos l) k
  rw [ginibreFlatCompactNormalization_eq_factorialRatio l k n]
  apply congrArg Complex.ofReal
  change Z=G*Real.exp (Real.log Z-Real.log G)
  rw [Real.exp_sub,Real.exp_log hZ,Real.exp_log hG,← mul_div_assoc,mul_div_cancel_left₀ _ hG.ne']

end NHBandPoisson
