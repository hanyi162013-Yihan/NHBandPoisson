module

public import NHBandPoisson.CrossoverArcSimplexCoefficient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Positive alternating coefficients yield the short-arc bound on the
logarithm of the limiting pinned second-moment kernel. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem crossoverArc_odd_factorial_lower (m : ℕ) :
    6^m*m.factorial≤(2*m+1).factorial := by
  induction m with
  | zero => decide
  | succ m hm =>
    have hFactor : 6*(m+1)≤(2*m+3)*(2*m+2) := by nlinarith
    calc
      6^(m+1)*(m+1).factorial = (6*(m+1))*(6^m*m.factorial) := by
        rw [pow_succ,Nat.factorial_succ]; ring
      _ ≤ (2*m+3)*(2*m+2)*(2*m+1).factorial := Nat.mul_le_mul hFactor hm
      _ = (2*m+3)*((2*m+2)*(2*m+1).factorial) := Nat.mul_assoc _ _ _
      _ = (2*m+3)*(2*m+2).factorial :=
        congrArg ((2*m+3)*·) (Nat.factorial_succ (2*m+1)).symm
      _ = (2*m+3).factorial := (Nat.factorial_succ (2*m+2)).symm
      _ = (2*(m+1)+1).factorial := congrArg Nat.factorial (by omega)

theorem crossoverArc_shortArcSeries_le_exp {d x : ℝ} (hd : 0≤d) (hx : 0≤x)
    {a : ℕ→ℝ} (h₀ : ∀ m,0≤a m)
    (hA : ∀ m,a m≤d^(2*m+1)/((2*m+1).factorial:ℝ)) :
    Summable (fun m ↦ x^m*a m) ∧
      (∑' m, x^m*a m)≤d*Real.exp (x*d^2/6) := by
  let z := x*d^2/6
  have hM (m : ℕ) : x^m*a m≤d*(z^m/(m.factorial:ℝ)) := by
    have hF : (6:ℝ)^m*(m.factorial:ℝ)≤((2*m+1).factorial:ℝ) := by
      exact_mod_cast crossoverArc_odd_factorial_lower m
    calc
      _ ≤ x^m*(d^(2*m+1)/((2*m+1).factorial:ℝ)) := mul_le_mul_of_nonneg_left (hA m) (pow_nonneg hx _)
      _ ≤ x^m*(d^(2*m+1)/((6:ℝ)^m*(m.factorial:ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hd _) (by positivity) hF)
          (pow_nonneg hx _)
      _ = _ := by unfold z; rw [pow_add,pow_mul,div_pow,mul_pow,pow_one]; ring
  have hs := (Real.summable_pow_div_factorial z).mul_left d
  have ha : Summable (fun m ↦ x^m*a m) :=
    .of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg hx _) (h₀ m)) hM hs
  refine ⟨ha,(ha.tsum_le_tsum hM hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  exact congrArg (d*·) ((NormedSpace.expSeries_div_hasSum_exp z).tsum_eq.trans
    (congrFun Real.exp_eq_exp_ℝ.symm z))

def crossoverArcShortArcCoefficient (k : ℝ → ℝ) (d : ℝ) : ℕ → ℝ
  | 0 => d
  | m+1 => crossoverArcSimplexCoefficient m d (crossoverArcHeatSpan k)

theorem crossoverArcShortArcCoefficient_bounds {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hkP : Function.Periodic k 1) (hkM : (∫ x in (0:ℝ)..1,k x)=1)
    {d : ℝ} (hd : 0≤d) (hd₁ : d≤1) (m : ℕ) :
    0≤crossoverArcShortArcCoefficient k d m ∧
      crossoverArcShortArcCoefficient k d m≤d^(2*m+1)/((2*m+1).factorial:ℝ) := by
  let H := sSup (k '' Set.Icc (3/2-d) (3/2+d))
  have hImage : IsCompact (k '' Set.Icc (3/2-d) (3/2+d)) := isCompact_Icc.image hk
  have hBound : ∀ x∈Set.Icc (3/2-d) (3/2+d), k x≤H :=
    fun x hx ↦ le_csSup hImage.bddAbove ⟨x,hx,rfl⟩
  have hH : 0≤H := (hk₀ (3/2)).trans (hBound _ ⟨by linarith,by linarith⟩)
  cases m with
  | zero => exact ⟨hd,by simp [crossoverArcShortArcCoefficient]⟩
  | succ n =>
    have h := crossoverArcHeatSimplexCoefficient_bounds n hk hk₀ hkP hkM hd hd₁ hH hBound
    rw [show 2*(n+1)+1=2*n+3 by omega]
    exact ⟨h.1,h.2.2⟩

def crossoverArcShortArcSecondMoment (k : ℝ → ℝ) (T d y : ℝ) : ℝ :=
  Real.exp (d*y)*(∑' m, (T*y)^m*crossoverArcShortArcCoefficient k d m)

theorem crossoverArcShortArcSecondMoment_bounds {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hkP : Function.Periodic k 1) (hkM : (∫ x in (0:ℝ)..1,k x)=1)
    {d T y : ℝ} (hd : 0<d) (hd₁ : d≤1) (hT : 0≤T) (hy : 0≤y) :
    0<crossoverArcShortArcSecondMoment k T d y ∧
      crossoverArcShortArcSecondMoment k T d y≤d*Real.exp ((d+T*d^2/6)*y) := by
  let a := crossoverArcShortArcCoefficient k d
  have hA := crossoverArcShortArcCoefficient_bounds hk hk₀ hkP hkM hd.le hd₁
  have h := crossoverArc_shortArcSeries_le_exp hd.le (mul_nonneg hT hy)
    (fun m ↦ (hA m).1) (fun m ↦ (hA m).2)
  have hLow : d≤∑' m, (T*y)^m*a m := by
    simpa [a,crossoverArcShortArcCoefficient] using h.1.le_tsum 0
      (fun m _ ↦ mul_nonneg (pow_nonneg (mul_nonneg hT hy) _) (hA m).1)
  refine ⟨mul_pos (Real.exp_pos _) (hd.trans_le hLow),?_⟩
  calc
    _ ≤ Real.exp (d*y)*(d*Real.exp (T*y*d^2/6)) :=
      mul_le_mul_of_nonneg_left h.2 (Real.exp_nonneg _)
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring

theorem crossoverArcShortArcSecondMoment_log_le {k : ℝ→ℝ} (hk : Continuous k)
    (hk₀ : ∀ x,0≤k x) (hkP : Function.Periodic k 1) (hkM : (∫ x in (0:ℝ)..1,k x)=1)
    {d T y : ℝ} (hd : 0<d) (hd₁ : d≤1) (hT : 0≤T) (hy : 0≤y) :
    Real.log (crossoverArcShortArcSecondMoment k T d y/d)≤(d+T*d^2/6)*y := by
  obtain ⟨hPos,hBound⟩ := crossoverArcShortArcSecondMoment_bounds hk hk₀ hkP hkM hd hd₁ hT hy
  apply (Real.log_le_iff_le_exp (div_pos hPos hd)).mpr
  rw [div_le_iff₀ hd,mul_comm]
  exact hBound

end NHBandPoisson
