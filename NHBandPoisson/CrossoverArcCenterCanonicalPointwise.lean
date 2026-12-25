module

public import NHBandPoisson.CrossoverArcCenterReferencePathLaw
public import NHBandPoisson.CrossoverArcPhysicalWidthRate

/-! Route the exact width bound to the original center reference
variables, including the physical gradient Jacobian. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

def crossoverArcCenterCanonicalReferenceValue {l : ℕ} (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ)
    (a R : Fin (l+1)→ℂ) (x : Ω[l]) : ℂ :=
  let b := x.1.val
  let y (i : Fin (l+1)) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let D := crossoverRankOneRegularSiteEdge b y R 0
  let Z := crossoverArcActualCanonicalSource b (fun i ↦ ε*a i) (fun i ↦ (ε*w)*g i)
  (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
    ((crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det)/(3/2:ℂ)

set_option maxHeartbeats 3300000 in
theorem exists_norm_crossoverArcCenterCanonicalReferenceValue_sub_ideal_le
    {B H Θ : ℝ} (hB : 0≤B) (hH : 0≤H) (hΘ : 0≤Θ) (w : ℂ) :
    ∃ C η : ℝ, 0<C ∧ 0<η ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ {W ρ : ℝ}, 1≤W → (l+1:ℝ)≤Θ*W → 0≤ρ → ρ≤η →
      ∀ (d : ℝ) (m : ℤ) (a R : Fin (l+1)→ℂ),
      (∀ i,‖a i‖≤B) → (∀ i,‖R i-1‖≤ρ) →
      ∀ x : Ω[l], crossoverArcCenterReferencePaths W m x∈crossoverArcReferencePathChart l H ρ →
      ‖crossoverArcCenterCanonicalReferenceValue W w d m a R x-
        crossoverArcCenterIdealReferenceValue W w d m x.1 x.2‖≤C*(ρ+(Real.sqrt W)⁻¹) := by
  have hP : 1≤Real.exp H := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hH
  obtain ⟨c,η,hc,hη,hE⟩ :=
    exists_norm_crossoverArcCenteredCanonicalDet_sub_ideal_widthRate hB hP (norm_nonneg w) hΘ
  let C := Real.exp (2*H)*c/(3/2)
  refine ⟨C,η,by dsimp only [C]; positivity,hη,?_⟩
  intro l hl W ρ hW hWidth hρ hρη d m a R ha hR x hx
  let b := x.1.val
  let y (i : Fin (l+1)) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let D := crossoverRankOneRegularSiteEdge b y R 0
  let Z := crossoverArcActualCanonicalSource b (fun i ↦ ε*a i) (fun i ↦ (ε*w)*g i)
  have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := by
    dsimp only [y]
    rw [Finset.sum_add_distrib,sum_crossoverRankOneScalarReference,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,crossoverRankOneWindingMean]
    field_simp
  have hScale : W*(l+1:ℝ)*‖ε‖^2=1 := by
    dsimp only [ε]
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hSmall (i : Fin (l+1)) : |b i|+|y i|≤ρ := by
    have h := hx.2 i
    change |crossoverArcPathMeshIncrement l (ringIncrementPathReadout (l+1) 1 x.1) i|+
      |crossoverArcPathMeshIncrement l (crossoverRankOneScalarReferencePath 0 W x.2+crossoverWindingPath m) i|≤ρ at h
    rwa [crossoverArcPathMeshIncrement_logReadout,crossoverArcPathMeshIncrement_angularReference] at h
  have hH₁ : ‖ringIncrementPathReadout (l+1) 1 x.1‖≤H :=
    (le_max_left _ _).trans hx.1
  have hMass := crossoverArcPhysicalMass_chart_bounds x.1 hH₁
  have h := hE l hl hW hWidth hρ hρη b y x.1.property m hy g a R ε w hScale le_rfl
    (fun i ↦ norm_crossoverArcIntervalMark_le_one d _) ha hMass.1 hSmall hR
  have hBound :
      ‖(crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det-
        (crossoverArcIdealForwardPhysicalBorder b y g (ε*w)).det‖≤c*(ρ+(Real.sqrt W)⁻¹) := h.2
  have hEq : crossoverArcCenterCanonicalReferenceValue W w d m a R x-
      crossoverArcCenterIdealReferenceValue W w d m x.1 x.2=
      (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        ((crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det-
          (crossoverArcIdealForwardPhysicalBorder b y g (ε*w)).det)/(3/2:ℂ) := by
    unfold crossoverArcCenterCanonicalReferenceValue crossoverArcCenterIdealReferenceValue
    change (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      ((crossoverArcCanonicalWeightedBorder b y g D Z).det/D.det)/(3/2:ℂ)-
      (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverArcIdealForwardPhysicalBorder b y g (ε*w)).det/(3/2:ℂ)=_
    ring
  rw [hEq,norm_div,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (crossoverRankOnePhysicalReciprocalJacobian_nonneg b)]
  have hThree : ‖(3/2:ℂ)‖=(3/2:ℝ) := by
    rw [norm_div,show (3:ℂ)=((3:ℝ):ℂ) by norm_num,show (2:ℂ)=((2:ℝ):ℂ) by norm_num]
    simp
  rw [hThree]
  refine (div_le_div_of_nonneg_right (mul_le_mul hMass.2 hBound (norm_nonneg _) (Real.exp_nonneg _))
    (by norm_num)).trans_eq ?_
  dsimp only [C]
  ring

end NHBandPoisson
