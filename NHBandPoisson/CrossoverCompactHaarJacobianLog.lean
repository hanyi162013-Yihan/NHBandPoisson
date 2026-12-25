module

public import NHBandPoisson.CrossoverCompactHaarFeedbackLimit
public import NHBandPoisson.CrossoverCompactHaarInverseTaylor
public import NHBandPoisson.GinibreHeatLocalLog

/-! After division by the cyclic linear determinant, the logarithm of the
cyclic Haar Jacobian is the sum of local power-map log densities
plus an exponentially small feedback term. -/

@[expose] public noncomputable section

open Set
open Filter
open scoped BigOperators Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {k : ℕ}

def crossoverCompactHaarJacobianLog (q : ℝ) {l : ℕ}
    (x : Fin (l+1)×(Fin k×Fin k)→ℝ) : ℝ :=
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight q
  let b := 1-a
  let y := ginibreCyclicCoordinateTransfer p a b x
  Real.log ((|(ginibreCyclicCoordinateJacobianMatrix p a b x).det| *
    (ginibreAngularProductChartDensity y/ginibreAngularProductChartDensity x))/
      ((b^(l+1)-(-a)^(l+1))^(k*k)))

set_option maxHeartbeats 4800000 in
theorem exists_abs_crossoverCompactHaarJacobianLog_sub_local_le
    (hk : 0<k) {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) :
    ∃ δ ρ K : ℝ,0<δ ∧ 0<ρ ∧ ρ<1 ∧ 0<K ∧ ∃ n₀ : ℕ,
      ∀ (l : ℕ),n₀≤l → ∀ q∈Icc (0:ℝ) qMax,∀ x : Fin (l+1)×(Fin k×Fin k)→ℝ,
      x∈ginibreCyclicTransferDomain δ →
      let b := 1-ginibreAngularIncrementWeight q
      let rd := ginibreHermitianCoordinateReadout k
      |crossoverCompactHaarJacobianLog q x-
        ∑ i,crossoverCompactHaarPowerLog b (rd (ginibreCyclicCoordinateMatrix x i))|≤K*ρ^(l+1) := by
  obtain ⟨d,hd,hDensity⟩ := Metric.eventually_nhds_iff.mp
    (eventually_ginibreExponentialChartDensity_pos (k:=k))
  obtain ⟨D,hD,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  obtain ⟨r,ρ,K,hr,hρ,hρ₁,hK,n₀,hFact⟩ :=
    exists_crossoverCompactHaarCyclicFactor_exp_feedback (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨θ,⟨hθ₀,hθ₁⟩,hRat⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  have hPow : Tendsto (fun l : ℕ ↦ θ^(l+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp (hPow.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  refine ⟨min r (d/(2*D)),max ρ θ,K+2*(k*k:ℕ),lt_min hr (div_pos hd (by positivity)),
    hρ.trans_le (le_max_left _ _),max_lt hρ₁ hθ₁,by positivity,max n₀ n₁,?_⟩
  intro l hl q hq x hx b rd
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight q
  let y := ginibreCyclicCoordinateTransfer p a b x
  let u (i : Fin (l+1)) := ginibreAngularCoordinateSlice k i x
  let R (i : Fin (l+1)) := ginibreExponentialChartDensity (b • u i)/ginibreExponentialChartDensity (u i)
  have hb : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le
    (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax₁)).1
  have hRead (i : Fin (l+1)) : rd (ginibreCyclicCoordinateMatrix x i)=u i :=
    ginibreHermitianCoordinateReadout_leftInverse k _
  have hU (i : Fin (l+1)) : ‖u i‖≤d/(2*D) := by
    rw [← hRead i]
    exact (norm_ginibreHermitianCoordinateReadout_le_operator (ginibreCyclicCoordinateMatrix x i)).trans
      ((hx i).trans (min_le_right _ _))
  have hPos₀ (i : Fin (l+1)) : 0<ginibreExponentialChartDensity (u i) := by
    apply hDensity
    rw [dist_zero_right]
    have h : d/(2*D)≤d/2 :=
      div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
    exact (hU i).trans_lt (h.trans_lt (half_lt_self hd))
  have hPos₁ (i : Fin (l+1)) : 0<ginibreExponentialChartDensity (b • u i) := by
    apply hDensity
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul (hWeight q hq).2 (hU i) (norm_nonneg _) hD₀.le).trans_lt ?_
    have h : D*(d/(2*D))=d/2 := by field_simp
    rw [h]
    exact half_lt_self hd
  have hR (i : Fin (l+1)) : 0<R i := div_pos (hPos₁ i) (hPos₀ i)
  obtain ⟨η,hη,hEq⟩ := hFact l ((le_max_left _ _).trans hl) q hq x
    (fun i ↦ (hx i).trans (min_le_left _ _))
  have hNorm :
      (|(ginibreCyclicCoordinateJacobianMatrix p a b x).det| *
        (ginibreAngularProductChartDensity y/ginibreAngularProductChartDensity x))/((b^(k*k))^(l+1)) =
        Real.exp η*(∏ i,R i) := by
    change |(ginibreCyclicCoordinateJacobianMatrix p a b x).det| *
      (ginibreAngularProductChartDensity y/ginibreAngularProductChartDensity x) =
      Real.exp η*(∏ i,b^(k*k)*R i) at hEq
    rw [hEq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    field_simp
  have hLocal : (∑ i,crossoverCompactHaarPowerLog b (rd (ginibreCyclicCoordinateMatrix x i)))=
      ∑ i,Real.log (R i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hRead,crossoverCompactHaarPowerLog,show R i=_ from rfl,
      Real.log_div (hPos₁ i).ne' (hPos₀ i).ne']
  let u := (-a/b)^(l+1)
  have hu : |u|≤θ^(l+1) := by
    dsimp only [u]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRat q hq) _
  have hu' : |u|≤1/2 := hu.trans (hn₁ l ((le_max_right _ _).trans hl))
  have hUPos : 0<1-u := by
    have h := (le_abs_self u).trans hu'
    linarith
  have hLogU : |Real.log (1-u)|≤2*|u| := by
    have h : |(1-u)-1|=|u| := by rw [show 1-u-1= -u by ring,abs_neg]
    exact (ginibreHeat_abs_log_le (h.trans_le hu')).trans_eq (by rw [h])
  have hLinear : (b^(l+1)-(-a)^(l+1))^(k*k)=((b^(k*k))^(l+1))*(1-u)^(k*k) := by
    have hMinus : b^(l+1)*u=(-a)^(l+1) := by
      dsimp only [u]
      rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
    rw [show b^(l+1)-(-a)^(l+1)=b^(l+1)*(1-u) by rw [mul_sub,mul_one,hMinus],
      mul_pow,pow_right_comm b (l+1) (k*k)]
  rw [hLocal]
  change |Real.log _ -∑ i,Real.log (R i)|≤_
  rw [hLinear,← div_div,hNorm,
    Real.log_div (mul_pos (Real.exp_pos η) (Finset.prod_pos fun i _ ↦ hR i)).ne' (pow_pos hUPos _).ne',
    Real.log_mul (Real.exp_pos η).ne' (Finset.prod_pos fun i _ ↦ hR i).ne',
    Real.log_exp,Real.log_prod (fun i _ ↦ (hR i).ne'),Real.log_pow]
  rw [show η+(∑ i,Real.log (R i))-(k*k:ℕ)*Real.log (1-u)-(∑ i,Real.log (R i))=
    η-(k*k:ℕ)*Real.log (1-u) by ring]
  have hCorrection : |(k*k:ℕ)*Real.log (1-u)|≤(2*(k*k:ℕ))*θ^(l+1) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((k*k:ℕ):ℝ))]
    exact (mul_le_mul_of_nonneg_left (hLogU.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
      (by positivity)).trans_eq (by ring)
  have hρ' := pow_le_pow_left₀ hρ.le (le_max_left ρ θ) (l+1)
  have hθ' := pow_le_pow_left₀ hθ₀ (le_max_right ρ θ) (l+1)
  calc
    _ ≤ K*ρ^(l+1)+(2*(k*k:ℕ))*θ^(l+1) := (abs_sub _ _).trans (add_le_add hη hCorrection)
    _ ≤ K*(max ρ θ)^(l+1)+(2*(k*k:ℕ))*(max ρ θ)^(l+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hρ' hK.le) (mul_le_mul_of_nonneg_left hθ' (by positivity))
    _ = _ := by ring

end NHBandPoisson
