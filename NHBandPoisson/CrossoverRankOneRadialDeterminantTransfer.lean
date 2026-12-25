module

public import NHBandPoisson.CrossoverRankOneRegularCoefficientMatrix
public import NHBandPoisson.GinibreExtensiveDeterminantBound

/-! The exact regular radial means differ from their leading values
by a diagonal perturbation whose extensive logarithmic error is
exponentially small in width at bounded aspect ratio. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix S S ℂ

theorem crossoverRankOneRegularSiteEdge_sub_radials (a : ℂ) (b y : J → ℝ) (R T : J → ℂ) :
    crossoverRankOneRegularSiteEdge b y R a-crossoverRankOneRegularSiteEdge b y T a =
      Matrix.diagonal (Sum.elim (fun i ↦ R i-T i) (fun _ ↦ 0)) := by
  ext (i|i) (j|j) <;> simp only [crossoverRankOneRegularSiteEdge,crossoverRankOneLocalGauged,
    crossoverRankOneSiteEdgeEquiv,crossoverRankOneTensorEquiv,ginibreRingAugmentedTensorEquiv,
    Matrix.sub_apply,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.coe_fn_mk,
    Matrix.diagonal_apply,Sum.elim_inl,Sum.elim_inr]
  · change ((if i=j ∧ (0:Fin 1)=0 then crossoverRankOneScalarMatrix (R i) 0 0 else 0)-
      (if i=j ∧ (0:Fin 1)=0 then crossoverRankOneScalarMatrix (T i) 0 0 else 0)) =
        if Sum.inl i=Sum.inl j then R i-T i else 0
    by_cases h : i=j <;> simp [h,crossoverRankOneScalarMatrix]
  · simp [crossoverLocalGaugedAugmented]
  · simp [crossoverLocalGaugedAugmented]
  · simp [crossoverLocalGaugedAugmented]

theorem norm_crossoverRankOneRegularMean_sub_flat_le (a : ℂ) (y : J → ℝ)
    (ha : ‖a‖^2≤1) {ρ : ℝ} (hρ : 0≤ρ) (hρ' : ρ≤1/2) (hy : ∀ i, |y i|≤ρ) (i : J) :
    ‖crossoverRankOneRegularMean a y i-((1-‖a‖^2:ℝ):ℂ)‖≤ρ := by
  let T := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  have hT : ‖T-1‖≤2*ρ/3 := (norm_crossoverRankOneAngularFactor_sub_one_le _ _).trans
    (by linarith only [hy ((finRotate (l+1)).symm i),hy i])
  have hT₁ : 2/3≤‖T‖ := by
    have h := norm_sub_norm_le T (1:ℂ)
    have h' := norm_sub_norm_le (1:ℂ) T
    rw [norm_one,← norm_sub_rev T 1] at h'
    linarith only [h',hT,hρ']
  have hT₀ : T≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<2/3).trans_le hT₁)
  have hq : ‖(Complex.normSq a:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact ha
  change ‖1-(Complex.normSq a:ℂ)/T-((1-‖a‖^2:ℝ):ℂ)‖≤ρ
  have he : 1-(Complex.normSq a:ℂ)/T-((1-‖a‖^2:ℝ):ℂ)=
      (Complex.normSq a:ℂ)*(T-1)/T := by
    rw [← Complex.normSq_eq_norm_sq a]
    push_cast
    field_simp [hT₀]
    ring
  rw [he,norm_div,norm_mul]
  apply (div_le_iff₀ (norm_pos_iff.mpr hT₀)).mpr
  calc
    _ ≤ 2*ρ/3 := (mul_le_of_le_one_left (norm_nonneg _) hq).trans hT
    _ = ρ*(2/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT₁ hρ

theorem exists_crossoverRankOneRegularSiteEdge_radial_log_error (a : ℂ) (b y : J → ℝ)
    (T R : J → ℂ) {K η : ℝ} (hK : 0≤K) (hη : 0≤η) (hSmall : K*η≤1/2)
    (hR : ∀ i, ‖R i-T i‖≤η)
    (hU : IsUnit (crossoverRankOneRegularSiteEdge b y T a).det)
    (hI : ‖(crossoverRankOneRegularSiteEdge b y T a)⁻¹‖≤K) :
    ∃ z : ℂ, (crossoverRankOneRegularSiteEdge b y R a).det=
      (crossoverRankOneRegularSiteEdge b y T a).det*Complex.exp z ∧
      ‖z‖≤2*K*((l+1:ℕ):ℝ)*η := by
  let A := crossoverRankOneRegularSiteEdge b y T a
  let D := crossoverRankOneRegularSiteEdge b y R a
  let d : S → ℂ := Sum.elim (fun i ↦ R i-T i) (fun _ ↦ 0)
  let Δ := Matrix.diagonal d
  have hΔ : D=A+Δ := by
    have h : D-A=Δ := crossoverRankOneRegularSiteEdge_sub_radials a b y R T
    rw [← h]
    abel
  have hd (i : S) : ‖d i‖≤η := by cases i with
    | inl i => exact hR i
    | inr i => simpa only [d,Sum.elim_inr,norm_zero] using hη
  have hNorm : ‖Δ‖≤η := by
    unfold Δ
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hη).mpr hd
  have hE : ‖A⁻¹*(0+Δ)‖≤1/2 := by
    rw [zero_add]
    exact (norm_mul_le _ _).trans ((mul_le_mul hI hNorm (norm_nonneg _) hK).trans hSmall)
  have hSum : (∑ j, ∑ i, ‖Δ i j‖)≤((l+1:ℕ):ℝ)*η := by
    unfold Δ
    simp only [Matrix.diagonal_apply,apply_ite, norm_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
      Fintype.sum_sum_type,d,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
    exact (Finset.sum_le_sum (g:=fun _ ↦ η) (fun i _ ↦ hR i)).trans_eq
      (by simp [nsmul_eq_mul])
  have hF : ginibreComplexFrobeniusSq Δ≤((l+1:ℕ):ℝ)*η^2 := by
    have hD (j : S) : (∑ i : S, ‖Δ i j‖^2)=‖d j‖^2 := by
      rw [Finset.sum_eq_single j]
      · simp [Δ,Matrix.diagonal_apply]
      · intro i _ hi
        simp [Δ,Matrix.diagonal_apply,hi]
      · simp
    unfold ginibreComplexFrobeniusSq
    simp only [hD,Fintype.sum_sum_type,d,Sum.elim_inl,Sum.elim_inr,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,add_zero]
    exact (Finset.sum_le_sum (g:=fun _ : J ↦ η^2)
      (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hR i) 2)).trans_eq (by simp [nsmul_eq_mul])
  obtain ⟨z,hz,hZ⟩ := exists_ginibreExtensiveDeterminantPerturbation A (0:M) Δ hU hE
  refine ⟨z,?_,?_⟩
  · change D.det=A.det*Complex.exp z
    rw [hΔ]
    simpa only [add_zero] using hz
  simp only [Matrix.mul_zero,Matrix.trace_zero,sub_zero,zero_add] at hZ
  have hN : 0≤((l+1:ℕ):ℝ) := Nat.cast_nonneg _
  refine hZ.trans ?_
  calc
    _ ≤ K*(((l+1:ℕ):ℝ)*η)+2*K^2*(((l+1:ℕ):ℝ)*η^2) := by
      gcongr
      exact ginibreComplexFrobeniusSq_nonneg _
    _ = K*(((l+1:ℕ):ℝ)*η)+(K*η)*(2*K*(((l+1:ℕ):ℝ)*η)) := by ring
    _ ≤ _ := by
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hSmall (by positivity))).trans_eq ?_
      ring

def crossoverRankOneFiniteRegularMean {n : ℕ} (k : ℕ) (a : ℂ) (y : Fin (n+1) → ℝ)
    (i : Fin (n+1)) : ℂ :=
  let W := (k+1:ℝ)
  let T := crossoverRankOneAngularFactor (y ((finRotate (n+1)).symm i)) (y i)
  crossoverRankOneRadialMoment k 1 W (Complex.normSq a:ℂ) T/
    crossoverRankOneRadialMoment k 0 W (Complex.normSq a:ℂ) T

theorem exists_crossoverRankOneRegularSiteEdge_finite_radial_log_error {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε r C : ℝ, 0<ε ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ n : ℕ, 3≤n+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (n+1) → ℝ), (∀ i, |b i|≤ε ∧ |y i|≤ε) →
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a
      let A := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
      ∃ z : ℂ, A.det=D.det*Complex.exp z ∧ ‖z‖≤C*((n+1:ℕ):ℝ)*r^(k+1) := by
  obtain ⟨η,r,C,hη,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialMoments_regular
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  obtain ⟨B,K,α,hB,hK,hα,HI⟩ := exists_crossoverRankOneRegularSiteEdge_inverse hδ
  let ε := min (min α (1/2)) (η/2)
  have hε : 0<ε := lt_min (lt_min hα (by norm_num)) (half_pos hη)
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hεI : ε≤α := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁ : ε≤1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂ : ε≤η/2 := min_le_right _ _
  have hPow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const r).const_mul (2*K)
  simp only [← pow_succ,zero_mul,mul_zero] at hPow
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hPow.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  refine ⟨ε,r,4*K,hε,hr,hr',by positivity,max N N₁,?_⟩
  intro k hk n hn a ha b y hb D A
  have hqa : ‖a‖^2≤1-δ := by linarith only [ha]
  have ha' : ‖a‖^2≤1 := by linarith only [hδ,hqa]
  have hRad (i : Fin (n+1)) :
      ‖crossoverRankOneFiniteRegularMean k a y i-crossoverRankOneRegularMean a y i‖≤2*r^(k+1) := by
    have hAng : |y ((finRotate (n+1)).symm i)|+|y i|≤η := by
      linarith only [(hb ((finRotate (n+1)).symm i)).2,(hb i).2,hε₂]
    have h := (H k ((le_max_left _ _).trans hk) (sq_nonneg ‖a‖) hqa hAng).2.2
    simpa only [crossoverRankOneFiniteRegularMean,crossoverRankOneRegularMean,Complex.normSq_eq_norm_sq] using h
  have hSize (i : Fin (n+1)) : |b i|≤ε ∧ |y i|≤ε ∧
      ‖crossoverRankOneRegularMean a y i-((1-‖a‖^2:ℝ):ℂ)‖≤ε :=
    ⟨(hb i).1,(hb i).2,norm_crossoverRankOneRegularMean_sub_flat_le a y ha' hε.le hε₁ (fun i ↦ (hb i).2) i⟩
  obtain ⟨_,hU,hInv⟩ := HI n hn a ha b y (crossoverRankOneRegularMean a y) hε.le hεI hSize
  have hSmall : K*(2*r^(k+1))≤1/2 := by
    rw [← mul_assoc,mul_comm K 2]
    exact (hN₁ k ((le_max_right _ _).trans hk)).le
  obtain ⟨z,hDet,hZ⟩ := exists_crossoverRankOneRegularSiteEdge_radial_log_error a b y
    (crossoverRankOneRegularMean a y) (crossoverRankOneFiniteRegularMean k a y) hK₀.le (by positivity)
    hSmall hRad hU hInv
  exact ⟨z,hDet,hZ.trans_eq (by ring)⟩

end NHBandPoisson
