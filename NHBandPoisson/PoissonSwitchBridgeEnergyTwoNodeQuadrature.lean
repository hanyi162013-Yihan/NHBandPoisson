module

public import NHBandPoisson.PoissonSwitchBridgeSinePowerHankel

/-! The two-node quadrature of the positive omitted-variance weights
reproduces the second through fifth original power sums. -/

@[expose] public noncomputable section

namespace NHBandPoisson.PlanarPoissonSample

local notation "S" => poissonSwitchBridgeSineVariancePowerTail

def poissonSwitchBridgeEnergyQuadratureDet (N : ℕ) : ℝ :=
  S 2 N*S 4 N-(S 3 N)^2

def poissonSwitchBridgeEnergyQuadratureSlope (N : ℕ) : ℝ :=
  (S 2 N*S 5 N-S 3 N*S 4 N)/poissonSwitchBridgeEnergyQuadratureDet N

def poissonSwitchBridgeEnergyQuadratureConstant (N : ℕ) : ℝ :=
  (S 3 N*S 5 N-(S 4 N)^2)/poissonSwitchBridgeEnergyQuadratureDet N

def poissonSwitchBridgeEnergyQuadraturePolynomial (N : ℕ) (x : ℝ) : ℝ :=
  x^2-poissonSwitchBridgeEnergyQuadratureSlope N*x+poissonSwitchBridgeEnergyQuadratureConstant N

def poissonSwitchBridgeEnergyQuadratureNode (N : ℕ) (upper : Bool) : ℝ :=
  let A := poissonSwitchBridgeEnergyQuadratureSlope N
  let B := poissonSwitchBridgeEnergyQuadratureConstant N
  let d := Real.sqrt (A^2-4*B)
  (A+(if upper then d else -d))/2

def poissonSwitchBridgeEnergyQuadratureWeight (N : ℕ) (upper : Bool) : ℝ :=
  let x := poissonSwitchBridgeEnergyQuadratureNode N false
  let y := poissonSwitchBridgeEnergyQuadratureNode N true
  (if upper then S 3 N-x*S 2 N else y*S 2 N-S 3 N)/(y-x)

def poissonSwitchBridgeEnergyQuadratureMoment (N j : ℕ) : ℝ :=
  poissonSwitchBridgeEnergyQuadratureWeight N false*(poissonSwitchBridgeEnergyQuadratureNode N false)^j+
    poissonSwitchBridgeEnergyQuadratureWeight N true*(poissonSwitchBridgeEnergyQuadratureNode N true)^j

theorem poissonSwitchBridgeEnergyQuadratureDet_pos (N : ℕ) :
    0 < poissonSwitchBridgeEnergyQuadratureDet N :=
  poissonSwitchBridgeSineVariancePowerTail_hankel_pos (q:=2) (by decide) N

theorem poissonSwitchBridgeEnergyQuadratureConstant_pos (N : ℕ) :
    0 < poissonSwitchBridgeEnergyQuadratureConstant N :=
  div_pos (poissonSwitchBridgeSineVariancePowerTail_hankel_pos (q:=3) (by decide) N)
    (poissonSwitchBridgeEnergyQuadratureDet_pos N)

theorem poissonSwitchBridgeEnergyQuadrature_orthogonality (N : ℕ) :
    let A := poissonSwitchBridgeEnergyQuadratureSlope N
    let B := poissonSwitchBridgeEnergyQuadratureConstant N
    S 4 N-A*S 3 N+B*S 2 N = 0 ∧ S 5 N-A*S 4 N+B*S 3 N = 0 := by
  intro A B
  have hd := (poissonSwitchBridgeEnergyQuadratureDet_pos N).ne'
  unfold A B poissonSwitchBridgeEnergyQuadratureSlope poissonSwitchBridgeEnergyQuadratureConstant
  constructor <;> field_simp [hd] <;> unfold poissonSwitchBridgeEnergyQuadratureDet <;> ring

set_option maxHeartbeats 1750000 in
theorem poissonSwitchBridgeEnergyQuadrature_nodes (N : ℕ) :
    let m := S 3 N/S 2 N
    let x := poissonSwitchBridgeEnergyQuadratureNode N false
    let y := poissonSwitchBridgeEnergyQuadratureNode N true
    0 < x ∧ x < m ∧ m < y ∧
      ∀ t : ℝ, poissonSwitchBridgeEnergyQuadraturePolynomial N t = (t-x)*(t-y) := by
  intro m x y
  let A := poissonSwitchBridgeEnergyQuadratureSlope N
  let B := poissonSwitchBridgeEnergyQuadratureConstant N
  let Δ := A^2-4*B
  let P := poissonSwitchBridgeEnergyQuadraturePolynomial N
  have hS₂ : 0 < S 2 N := poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N
  have hS₃ : 0 < S 3 N := poissonSwitchBridgeSineVariancePowerTail_pos (q:=3) (by decide) N
  have hm : 0 < m := div_pos hS₃ hS₂
  have hB : 0 < B := poissonSwitchBridgeEnergyQuadratureConstant_pos N
  have hD := poissonSwitchBridgeEnergyQuadratureDet_pos N
  have hEq : P m = -poissonSwitchBridgeEnergyQuadratureDet N/(S 2 N)^2 := by
    have hO : S 4 N-A*S 3 N+B*S 2 N = 0 := (poissonSwitchBridgeEnergyQuadrature_orthogonality N).1
    have he : A*m-B = S 4 N/S 2 N := by
      unfold m
      field_simp [hS₂.ne']
      linarith
    rw [show P m = m^2-(A*m-B) by change m^2-A*m+B = _; ring,he]
    unfold m poissonSwitchBridgeEnergyQuadratureDet
    field_simp [hS₂.ne']
    ring
  have hM : P m < 0 := by rw [hEq]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hD) (sq_pos_of_pos hS₂)
  have hΔ : 0 < Δ := by
    change m^2-A*m+B < 0 at hM
    unfold Δ
    nlinarith [sq_nonneg (2*m-A)]
  have hx : x = (A-Real.sqrt Δ)/2 := rfl
  have hy : y = (A+Real.sqrt Δ)/2 := rfl
  have hxy : x < y := by
    rw [hx,hy]
    linarith [Real.sqrt_pos.mpr hΔ]
  have hFac (t : ℝ) : P t = (t-x)*(t-y) := by
    rw [hx,hy]
    change t^2-A*t+B = _
    calc
      _ = t^2-A*t+(A^2-(Real.sqrt Δ)^2)/4 := by rw [Real.sq_sqrt hΔ.le]; unfold Δ; ring
      _ = _ := by ring
  have hBetween : x < m ∧ m < y := by
    have hNeg : (m-x)*(m-y) < 0 := (hFac m) ▸ hM
    constructor
    · by_contra! h
      exact hNeg.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hxy.le)))
    · by_contra! h
      exact hNeg.not_ge (mul_nonneg (sub_nonneg.mpr (hxy.le.trans h)) (sub_nonneg.mpr h))
  have hy₀ : 0 < y := hm.trans hBetween.2
  have hProd : x*y = B := by
    have h := hFac 0
    change (0:ℝ)^2-A*0+B = (0-x)*(0-y) at h
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,zero_add,zero_sub,neg_mul_neg] using h.symm
  exact ⟨pos_of_mul_pos_left (hProd ▸ hB) hy₀.le,hBetween.1,hBetween.2,hFac⟩

theorem poissonSwitchBridgeEnergyQuadrature_weights_pos (N : ℕ) (upper : Bool) :
    0 < poissonSwitchBridgeEnergyQuadratureWeight N upper := by
  let x := poissonSwitchBridgeEnergyQuadratureNode N false
  let y := poissonSwitchBridgeEnergyQuadratureNode N true
  let m := S 3 N/S 2 N
  obtain ⟨_,hx,hy,_⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have hS₂ : 0 < S 2 N := poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N
  have hd : 0 < y-x := sub_pos.mpr (hx.trans hy)
  cases upper
  · change 0 < (y*S 2 N-S 3 N)/(y-x)
    exact div_pos (sub_pos.mpr ((div_lt_iff₀ hS₂).mp hy)) hd
  · change 0 < (S 3 N-x*S 2 N)/(y-x)
    exact div_pos (sub_pos.mpr ((lt_div_iff₀ hS₂).mp hx)) hd

theorem poissonSwitchBridgeEnergyQuadrature_moments (N : ℕ) :
    (∀ j : ℕ, j ≤ 3 → poissonSwitchBridgeEnergyQuadratureMoment N j = S (j+2) N) := by
  let A := poissonSwitchBridgeEnergyQuadratureSlope N
  let B := poissonSwitchBridgeEnergyQuadratureConstant N
  let x := poissonSwitchBridgeEnergyQuadratureNode N false
  let y := poissonSwitchBridgeEnergyQuadratureNode N true
  let w := poissonSwitchBridgeEnergyQuadratureWeight N false
  let v := poissonSwitchBridgeEnergyQuadratureWeight N true
  let M := poissonSwitchBridgeEnergyQuadratureMoment N
  obtain ⟨_,hx,hy,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  have hd : 0 < y-x := sub_pos.mpr (hx.trans hy)
  have hw : w = (y*S 2 N-S 3 N)/(y-x) := rfl
  have hv : v = (S 3 N-x*S 2 N)/(y-x) := rfl
  have h₀ : M 0 = S 2 N := by
    change w*x^0+v*y^0 = _
    rw [pow_zero,pow_zero,mul_one,mul_one,hw,hv,← add_div]
    apply (div_eq_iff hd.ne').mpr
    ring
  have h₁ : M 1 = S 3 N := by
    change w*x^1+v*y^1 = _
    rw [pow_one,pow_one,hw,hv,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    apply (div_eq_iff hd.ne').mpr
    ring
  have hRoot (t : ℝ) (h : t = x ∨ t = y) : t^2 = A*t-B := by
    have ht : (t-x)*(t-y) = 0 := by rcases h with rfl | rfl <;> simp
    have hh := (hFac t).trans ht
    change t^2-A*t+B = 0 at hh
    linarith
  have hRec (j : ℕ) : M (j+2) = A*M (j+1)-B*M j := by
    change w*x^(j+2)+v*y^(j+2) = A*(w*x^(j+1)+v*y^(j+1))-B*(w*x^j+v*y^j)
    rw [pow_add x j 2,pow_add y j 2,pow_add x j 1,pow_add y j 1,hRoot x (Or.inl rfl),hRoot y (Or.inr rfl)]
    simp only [pow_one]
    ring
  have hO := poissonSwitchBridgeEnergyQuadrature_orthogonality N
  change S 4 N-A*S 3 N+B*S 2 N = 0 ∧ S 5 N-A*S 4 N+B*S 3 N = 0 at hO
  have h₂ : M 2 = S 4 N := by rw [show M 2 = A*M 1-B*M 0 from hRec 0,h₁,h₀]; linarith [hO.1]
  have h₃ : M 3 = S 5 N := by rw [show M 3 = A*M 2-B*M 1 from hRec 1,h₂,h₁]; linarith [hO.2]
  intro j hj
  interval_cases j
  exacts [h₀,h₁,h₂,h₃]

end NHBandPoisson.PlanarPoissonSample
