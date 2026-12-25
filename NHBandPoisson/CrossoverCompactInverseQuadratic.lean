module

public import NHBandPoisson.GinibreCyclicAngularErrors
public import NHBandPoisson.GinibreAngularLocalJacobianBounds
public import NHBandPoisson.CrossoverCompactCubicCouplingBound

/-! The second term of the nonlinear inverse filter is the linear
inverse applied to the negative quadratic BCH commutator. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem cyclicInverse_sub {J : Type*}
    (prev : J→J) (β₀ β₁ : ℝ) (N : ℕ) (u v : J→M) :
    ginibreCyclicLinearFilterInverse prev β₀ β₁ N (u-v)=
      ginibreCyclicLinearFilterInverse prev β₀ β₁ N u-ginibreCyclicLinearFilterInverse prev β₀ β₁ N v :=
  funext fun i ↦ (ginibreCyclicLinearFilterInverse_sub prev β₀ β₁ N u v i).symm

theorem norm_ginibreCyclicLinearFilterInverse_sup_le {J E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (prev : J→J) (β₀ β₁ : ℝ) (N : ℕ) (hN : 0<N)
    {ρ S : ℝ} (hρ₀ : 0≤ρ) (hρ : ρ<1) (hβ : 1/2≤β₁) (hRat : |(-β₀)/β₁|≤ρ)
    (y : J→E) (hy : ∀ i,‖y i‖≤S) (i : J) :
    ‖ginibreCyclicLinearFilterInverse prev β₀ β₁ N y i‖≤(2/(1-ρ)^2)*S := by
  have hS : 0≤S := (norm_nonneg (y i)).trans (hy i)
  have hSum : (∑ j∈Finset.range N,ρ^j)≤(1-ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ₀ hρ]
    exact (summable_geometric_of_lt_one hρ₀ hρ).sum_le_tsum _ fun j _ ↦ pow_nonneg hρ₀ j
  refine (norm_ginibreCyclicLinearFilterInverse_uniform_le prev β₀ β₁ N hN hρ hβ hRat y i).trans ?_
  calc
    _ ≤ (2/(1-ρ))*(∑ j∈Finset.range N,ρ^j*S) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hy _) (pow_nonneg hρ₀ j)) (by positivity)
    _ ≤ (2/(1-ρ))*((1-ρ)⁻¹*S) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSum hS) (by positivity)
    _ = _ := by field_simp [sub_ne_zero.mpr hρ.ne']

private theorem ginibreAngularBCHCommutator_sub_two (X Y U V : M) :
    ginibreAngularBCHCommutator X Y-ginibreAngularBCHCommutator U V=
      ginibreAngularBCHCommutator (X-U) Y+ginibreAngularBCHCommutator U (Y-V) := by
  simp only [ginibreAngularBCHCommutator,← smul_add,← smul_sub]
  congr 1
  noncomm_ring

def crossoverCompactFilteredCommutator {J : Type*} (prev : J→J) (β₀ β₁ : ℝ) (z : J→M) (i : J) : M :=
  ginibreAngularBCHCommutator (β₀ • z (prev i)) (β₁ • z i)

set_option maxHeartbeats 7800000 in
theorem exists_norm_crossoverCompactInverse_sub_quadratic_le (hk : 0<k) {qMax : ℝ}
    (hqMax₀ : 0≤qMax) (hqMax : qMax<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ (l : ℕ) (q : ℝ),q∈Icc (0:ℝ) qMax →
      ∀ (ξ : Fin (l+1)→M) (r : ℝ),(∀ i,‖ξ i‖≤r) → r≤δ →
      let prev := ((finRotate (l+1)).symm : Fin (l+1)→Fin (l+1))
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let ζ := ginibreCyclicIncrementTransfer prev β₀ β₁ ξ
      let Ψ := ginibreCyclicLinearFilterInverse (E:=M) prev β₀ β₁ (l+1)
      let Y := Ψ ζ
      let Q := Ψ (crossoverCompactFilteredCommutator prev β₀ β₁ Y)
      (∀ i,‖Y i‖≤C*r) ∧ (∀ i,‖Q i‖≤C*r^2) ∧
        (∀ i,‖ξ i-Y i‖≤C*r^2) ∧ (∀ i,‖ξ i-(Y i-Q i)‖≤C*r^3) := by
  obtain ⟨ρ,⟨hρ₀,hρ⟩,hRatio⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax
  obtain ⟨B,hB,hWeight⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  obtain ⟨A,d,hA,hd,hBCH⟩ := exists_norm_ginibreHermitianLogProduct_sub_BCH_le (k:=k) hk
  let K := 2/(1-ρ)^2
  let F := A*B^3+B^2
  let V := 1+K*F
  let C := V+K*(B*V)^2+K*F+K*(A*B^3+B^2*(K*F)*(1+V))
  let δ := min 1 (d/B)
  have hK : 0<K := by unfold K; positivity
  have hF : 0<F := by unfold F; positivity
  have hV : 0<V := by unfold V; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,δ,hC,lt_min zero_lt_one (div_pos hd hB₀),?_⟩
  intro l q hq ξ r hξ hr prev β₀ β₁ ζ Ψ Y Q
  let Φ := ginibreCyclicLinearFilter (E:=M) prev β₀ β₁
  let J := crossoverCompactFilteredCommutator (k:=k) prev β₀ β₁
  have hr₀ : 0≤r := (norm_nonneg (ξ 0)).trans (hξ 0)
  have hr₁ : r≤1 := hr.trans (min_le_left _ _)
  have hBr : B*r≤d := by
    have h := (le_div_iff₀ hB₀).mp (hr.trans (min_le_right _ _))
    simpa only [mul_comm] using h
  obtain ⟨hβ₀,hβ₁⟩ := hWeight q hq
  have hβ : 1/2≤β₁ := (ginibreAngularIncrementWeight_contracts q hq.1 (hq.2.trans_lt hqMax)).1
  have hRat : |(-β₀)/β₁|≤ρ := hRatio q hq
  obtain ⟨hLeft,_⟩ := ginibreCyclicLinearFilter_leftRightInverse (E:=M) prev β₀ β₁ (l+1)
    (Nat.succ_pos l) (ginibreFinRotateSymm_iterate_cycle l) (by linarith) (hRat.trans_lt hρ)
  have hInv (z : Fin (l+1)→M) {S : ℝ} (hz : ∀ i,‖z i‖≤S) (i : Fin (l+1)) :
      ‖Ψ z i‖≤K*S :=
    norm_ginibreCyclicLinearFilterInverse_sup_le prev β₀ β₁ (l+1) (Nat.succ_pos l) hρ₀ hρ hβ hRat z hz i
  have hScale₀ (x : M) {S : ℝ} (hx : ‖x‖≤S) : ‖β₀ • x‖≤B*S := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hβ₀ hx (norm_nonneg _) hB₀.le
  have hScale₁ (x : M) {S : ℝ} (hx : ‖x‖≤S) : ‖β₁ • x‖≤B*S := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hβ₁ hx (norm_nonneg _) hB₀.le
  have hLocal (i : Fin (l+1)) : ‖ζ i-(Φ ξ i+J ξ i)‖≤A*B^3*r^3 := by
    have h := hBCH (β₀ • ξ (prev i)) (β₁ • ξ i) (B*r) (hScale₀ _ (hξ _)) (hScale₁ _ (hξ _)) hBr
    rw [ginibreHermitianBCHQuadratic_eq] at h
    exact h.trans_eq (by ring)
  have hr32 : r^3≤r^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hr₁
  have hr21 : r^2≤r := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ hr₀
  have hFErr (i : Fin (l+1)) : ‖(Φ ξ-ζ) i‖≤F*r^2 := by
    have hComm : ‖J ξ i‖≤(B*r)^2 :=
      norm_ginibreAngularBCHCommutator_le _ _ (hScale₀ _ (hξ _)) (hScale₁ _ (hξ _))
    change ‖Φ ξ i-ζ i‖≤_
    have hEq : Φ ξ i-ζ i= -J ξ i-(ζ i-(Φ ξ i+J ξ i)) := by abel
    rw [hEq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add hComm ((hLocal i).trans
      (mul_le_mul_of_nonneg_left hr32 (by positivity)))).trans_eq (by unfold F; ring)
  have hD (i : Fin (l+1)) : ‖ξ i-Y i‖≤K*F*r^2 := by
    have he : Ψ (Φ ξ-ζ)=ξ-Y := by
      simp only [Ψ,Φ,Y,cyclicInverse_sub,hLeft ξ]
    have hh := hInv (Φ ξ-ζ) hFErr i
    rw [he,Pi.sub_apply] at hh
    exact hh.trans_eq (by ring)
  have hY (i : Fin (l+1)) : ‖Y i‖≤V*r := by
    calc
      _ ≤ ‖Y i-ξ i‖+‖ξ i‖ := norm_le_norm_sub_add _ _
      _ ≤ (K*F)*r^2+r := by rw [norm_sub_rev]; exact add_le_add (hD i) (hξ i)
      _ ≤ (K*F)*r+r := add_le_add (mul_le_mul_of_nonneg_left hr21 (by positivity)) le_rfl
      _ = _ := by unfold V; ring
  have hQ (i : Fin (l+1)) : ‖Q i‖≤K*(B*V)^2*r^2 := by
    have hJ (j : Fin (l+1)) : ‖J Y j‖≤(B*V)^2*r^2 := by
      exact (norm_ginibreAngularBCHCommutator_le _ _ (hScale₀ _ (hY _)) (hScale₁ _ (hY _))).trans_eq (by ring)
    exact (hInv (J Y) hJ i).trans_eq (by ring)
  have hJDiff (i : Fin (l+1)) : ‖J ξ i-J Y i‖≤B^2*(K*F)*(1+V)*r^3 := by
    unfold J crossoverCompactFilteredCommutator
    rw [ginibreAngularBCHCommutator_sub_two,← smul_sub,← smul_sub]
    have h₁ := (norm_ginibreAngularBCHCommutator_le_mul (β₀ • (ξ (prev i)-Y (prev i))) (β₁ • ξ i)).trans
      (mul_le_mul (hScale₀ _ (hD _)) (hScale₁ _ (hξ _)) (norm_nonneg _) (by positivity))
    have h₂ := (norm_ginibreAngularBCHCommutator_le_mul (β₀ • Y (prev i)) (β₁ • (ξ i-Y i))).trans
      (mul_le_mul (hScale₀ _ (hY _)) (hScale₁ _ (hD _)) (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  let S := A*B^3+B^2*(K*F)*(1+V)
  have hSecond (i : Fin (l+1)) : ‖(Φ ξ-(ζ-J Y)) i‖≤S*r^3 := by
    have he : (Φ ξ-(ζ-J Y)) i= -(ζ i-(Φ ξ i+J ξ i))-(J ξ i-J Y i) := by
      simp only [Pi.sub_apply]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add (hLocal i) (hJDiff i)).trans_eq (by unfold S; ring)
  have hR (i : Fin (l+1)) : ‖ξ i-(Y i-Q i)‖≤K*S*r^3 := by
    have he : Ψ (Φ ξ-(ζ-J Y))=ξ-(Y-Q) := by
      simp only [Ψ,Φ,Y,Q,J,cyclicInverse_sub,hLeft ξ]
    have hh := hInv (Φ ξ-(ζ-J Y)) hSecond i
    rw [he,Pi.sub_apply,Pi.sub_apply] at hh
    exact hh.trans_eq (by ring)
  refine ⟨fun i ↦ (hY i).trans ?_,fun i ↦ (hQ i).trans ?_,
    fun i ↦ (hD i).trans ?_,fun i ↦ (hR i).trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hr₀
    change V≤V+K*(B*V)^2+K*F+K*S
    linarith only [show 0≤K*(B*V)^2 by positivity,show 0≤K*F by positivity,show 0≤K*S by unfold S; positivity]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change K*(B*V)^2≤V+K*(B*V)^2+K*F+K*S
    linarith only [hV,show 0≤K*F by positivity,show 0≤K*S by unfold S; positivity]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change K*F≤V+K*(B*V)^2+K*F+K*S
    linarith only [hV,show 0≤K*(B*V)^2 by positivity,show 0≤K*S by unfold S; positivity]
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀ 3)
    change K*S≤V+K*(B*V)^2+K*F+K*S
    linarith only [hV,show 0≤K*(B*V)^2 by positivity,show 0≤K*F by positivity]

end NHBandPoisson
