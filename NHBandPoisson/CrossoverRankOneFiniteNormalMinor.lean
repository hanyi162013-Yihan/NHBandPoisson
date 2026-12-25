module

public import NHBandPoisson.CrossoverRankOnePhysicalNormalApproximation
public import NHBandPoisson.CrossoverRankOneRadialDeterminantTransfer

/-! Finite-width physical normal factors approach the spatial
overlap uniformly on regular rank-one charts. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOnePhysicalReciprocalJacobian (b : J → ℝ) : ℝ :=
  (∑ i, (crossoverRankOnePhysicalMass b i)⁻¹)/((l+1:ℕ):ℝ)

def crossoverRankOnePhysicalNormalFactor (a : ℂ) (b y : J → ℝ)
    (D : Matrix (J ⊕ J) (J ⊕ J) ℂ) : ℂ :=
  let F := crossoverRankOnePhysicalMass b
  let U := crossoverRankOneAngularScalar y
  let v := crossoverRankOnePositiveNormal F
  let z := crossoverRankOneReciprocalNormal F
  let L := crossoverPairedNormalColumns (fun i ↦ U i*v i) (fun i ↦ (z i:ℂ))
  let R := crossoverPairedNormalColumns (fun i ↦ (v i:ℂ)) (fun i ↦ U i*z i)
  let d := (((1-‖a‖^2:ℝ):ℂ)⁻¹*(3/2:ℂ))
  (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*(Lᴴ*D⁻¹*R).det/d

def crossoverRankOnePhysicalSpatialOverlap (b y : J → ℝ) : ℂ :=
  let F := crossoverRankOnePhysicalMass b
  let U := crossoverRankOneAngularScalar y
  ((∑ i, (F i:ℂ)*star (U i))/((l+1:ℕ):ℂ))*
    ((∑ i, ((F i:ℂ)⁻¹)*U i)/((l+1:ℕ):ℂ))

theorem crossoverRankOnePhysicalReciprocalJacobian_nonneg (b : J → ℝ) :
    0≤crossoverRankOnePhysicalReciprocalJacobian b :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (crossoverRankOnePhysicalMass_pos b i).le)
    (Nat.cast_nonneg _)

private theorem norm_crossoverRankOneNormalReciprocal_le (a : ℂ) {δ : ℝ} (hδ : 0<δ)
    (ha : δ≤1-‖a‖^2) :
    ‖crossoverRankOneNormalReciprocal a‖≤δ⁻¹+3/2 := by
  have hr : 0<(1-‖a‖^2:ℝ) := hδ.trans_le ha
  unfold crossoverRankOneNormalReciprocal
  refine (l2_norm_ginibreFromBlocks_le _ _ _ _).trans ?_
  simp only [norm_smul,norm_one,mul_one,norm_zero,add_zero,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hr.le,norm_div,Complex.norm_ofNat]
  exact add_le_add (inv_anti₀ hδ ha) le_rfl

set_option maxHeartbeats 1250000 in
theorem exists_norm_crossoverRankOneFinitePhysicalNormalFactor_sub_overlap_le {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε r C : ℝ, 0<ε ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ n : ℕ, 3≤n+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (n+1) → ℝ) (m : ℤ), (∑ i, b i)=0 → (∑ i, y i)=2*Real.pi*(m:ℝ) →
      ∀ {ρ : ℝ}, 0≤ρ → ρ≤ε → (∀ i, |b i|+|y i|≤ρ) →
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
      ‖crossoverRankOnePhysicalNormalFactor a b y D-crossoverRankOnePhysicalSpatialOverlap b y‖≤
        C*crossoverRankOnePhysicalReciprocalJacobian b*(ρ+r^(k+1)) := by
  obtain ⟨B,K,α,hB,hK,hα,H⟩ := exists_crossoverRankOneRegularSiteEdge_inverse hδ
  obtain ⟨η,r,T,hη,hr,hr',hT,N,Hrad⟩ := exists_crossoverRankOneRadialMoments_regular
    (sub_nonneg.mpr hδ₁) (sub_lt_self _ hδ)
  let ε := min (min (α/2) (1/2)) (η/2)
  let K' := max K (δ⁻¹+3/2)
  have hK' : 1≤K' := hK.trans (le_max_left _ _)
  have hK'₀ : 0<K' := zero_lt_one.trans_le hK'
  have hε : 0<ε := lt_min (lt_min (half_pos hα) (by norm_num)) (half_pos hη)
  have hεα : ε≤α/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁ : ε≤1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε≤η/2 := min_le_right _ _
  have hPow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const r).const_mul 2
  simp only [← pow_succ,zero_mul,mul_zero] at hPow
  obtain ⟨N',hN'⟩ := eventually_atTop.1 (hPow.eventually (gt_mem_nhds (half_pos hα)))
  refine ⟨ε,r,4*K'^4*(2*B+3),hε,hr,hr',by positivity,max N N',?_⟩
  intro k hk n hn a ha b y m hb hy ρ hρ hρ' hSize D
  have hq : ‖a‖^2≤1-δ := by linarith only [ha]
  have ha' : ‖a‖^2<1 := by linarith only [ha,hδ]
  have hyρ (i : Fin (n+1)) : |y i|≤ρ := (le_add_of_nonneg_left (abs_nonneg _)).trans (hSize i)
  have hbρ (i : Fin (n+1)) : |b i|≤ρ := (le_add_of_nonneg_right (abs_nonneg _)).trans (hSize i)
  let u := ρ+2*r^(k+1)
  have hu : 0≤u := by unfold u; positivity
  have huα : u≤α := by
    have h := hN' k ((le_max_right _ _).trans hk)
    change 2*r^(k+1)<α/2 at h
    unfold u
    linarith only [h,hρ'.trans hεα]
  have hRad (i : Fin (n+1)) :
      ‖crossoverRankOneFiniteRegularMean k a y i-crossoverRankOneRegularMean a y i‖≤2*r^(k+1) := by
    have hAng : |y ((finRotate (n+1)).symm i)|+|y i|≤η :=
      by linarith only [hyρ ((finRotate (n+1)).symm i),hyρ i,hρ'.trans hεη]
    have h := (Hrad k ((le_max_left _ _).trans hk) (sq_nonneg ‖a‖) hq hAng).2.2
    simpa only [crossoverRankOneFiniteRegularMean,crossoverRankOneRegularMean,
      Complex.normSq_eq_norm_sq] using h
  have hSize' (i : Fin (n+1)) : |b i|≤u ∧ |y i|≤u ∧
      ‖crossoverRankOneFiniteRegularMean k a y i-((1-‖a‖^2:ℝ):ℂ)‖≤u := by
    have hρu : ρ≤u := le_add_of_nonneg_right (by positivity)
    refine ⟨(hbρ i).trans hρu,(hyρ i).trans hρu,?_⟩
    calc
      _ ≤ ‖crossoverRankOneFiniteRegularMean k a y i-crossoverRankOneRegularMean a y i‖+
          ‖crossoverRankOneRegularMean a y i-((1-‖a‖^2:ℝ):ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub .. 
      _ ≤ 2*r^(k+1)+ρ := add_le_add (hRad i)
        (norm_crossoverRankOneRegularMean_sub_flat_le a y ha'.le hρ (hρ'.trans hε₁) hyρ i)
      _ = u := add_comm _ _
  obtain ⟨hD,hU,hI⟩ := H n hn a ha b y (crossoverRankOneFiniteRegularMean k a y) hu huα hSize'
  have hRec := (norm_crossoverRankOneNormalReciprocal_le a hδ ha).trans (le_max_right K _)
  have h := norm_crossoverRankOnePhysicalNormalMinor_sub_overlap_le a ha' D hU hK'
    (hI.trans (le_max_left _ _)) hRec b y hb m hy hρ (hρ'.trans (hε₁.trans (by norm_num))) hSize
  change ‖crossoverRankOnePhysicalNormalFactor a b y D-crossoverRankOnePhysicalSpatialOverlap b y‖ ≤
    4*crossoverRankOnePhysicalReciprocalJacobian b*K'^4*(‖D-ginibreFlatAugmentedSiteEdge (n+1) a‖+3*ρ) at h
  have hJ := crossoverRankOnePhysicalReciprocalJacobian_nonneg b
  refine h.trans ?_
  calc
    _ ≤ 4*crossoverRankOnePhysicalReciprocalJacobian b*K'^4*(B*u+3*ρ) := by gcongr
    _ ≤ 4*crossoverRankOnePhysicalReciprocalJacobian b*K'^4*((2*B+3)*(ρ+r^(k+1))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold u
      nlinarith only [mul_nonneg hB.le hρ,pow_nonneg hr.le (k+1)]
    _ = _ := by ring

end NHBandPoisson
