module

public import NHBandPoisson.CrossoverArcSpatialWeightTransfer
public import NHBandPoisson.CrossoverArcDiscreteOccupation
public import NHBandPoisson.CrossoverArcCenterRegularReferenceMomentLimit

/-! Keeping the full microscopic pin and spatial reweighting gives the
same explicit short-arc determinant moment under the center reference law. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ComplexConjugate

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

theorem exists_tendsto_crossoverArcCenterSpatialWeight_shortArcSecondMoment
    (l k : ℕ→ℕ) (hl : ∀ n,3≤l n+1) (hL : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B) :
    ∃ r>0, ∀ ρ∈Ioc 0 r,
      let W (n : ℕ) : ℝ := k n+1
      let hW (n : ℕ) : 0<W n := by positivity
      let T n := 3*((l n+1:ℝ)/W n)/2
      let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      let μ n := (crossoverArcCenterReferenceLaw (l n) (hW n) : Measure Ω[l n])
      let ε n : ℂ := ((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ)
      let F n m := crossoverArcCenterRegularReferenceValue ρ (k n) (W n) w d m (a n)
      let M n m := crossoverArcCenterSpatialWeight ρ (k n) m (crossoverArcDiscreteInterval (l n) d) (a n) (ε n) w
      Tendsto (fun n ↦ ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*
        ∫ z,F n m z*M n m z ∂μ n)) atTop
          (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ)) := by
  let W (n : ℕ) : ℝ := k n+1
  let ε (n : ℕ) : ℂ := ((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ)
  let A n := crossoverArcDiscreteInterval (l n) d
  have hcal n : (k n+1:ℝ)*(l n+1:ℝ)*‖ε n‖^2=1 ∧ ∀ i, ‖a n i‖≤B := by
    refine ⟨?_,ha n⟩
    have hW : 0<W n := by unfold W; positivity
    have hL : 0<(l n+1:ℝ) := by positivity
    dsimp only [ε]
    change W n*(l n+1:ℝ)*‖(↑((Real.sqrt ((l n+1:ℝ)*W n))⁻¹):ℂ)‖^2=1
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨r₁,hr₁,HM⟩ := exists_tendsto_crossoverArcCenterSpatialWeight_sub_occupation l k hl hL hk hτ hRatio
    A a ε w (tendsto_card_crossoverArcDiscreteInterval_div l hL d) (Eventually.of_forall hcal)
  obtain ⟨r₂,K,hr₂,_,HQ⟩ := exists_eventually_integral_pow_crossoverArcCenterRegularReferenceValue_le
    l k hl hk hRatio w d a hB ha (n:=2) (by decide)
  obtain ⟨r₃,hr₃,HF⟩ := exists_tendsto_crossoverArcCenterRegularReference_shortArcSecondMoment
    l k hl hL hk hτ hRatio hw d.property.1 d.property.2 a hB ha
  refine ⟨min (min r₁ r₂) r₃,lt_min (lt_min hr₁ hr₂) hr₃,?_⟩
  intro ρ hρ W' hW T S μ ε' F M
  let E := Complex.exp (((d:ℝ)*‖w‖^2:ℝ):ℂ)
  have hwgt := HM ρ ⟨hρ.1,((hρ.2.trans (min_le_left _ _)).trans (min_le_left _ _))⟩ F K (by
    filter_upwards [HQ ρ ((hρ.2.trans (min_le_left _ _)).trans (min_le_right _ _))] with n hn m
    exact ⟨(memLp_two_iff_integrable_sq_norm (measurable_crossoverArcCenterRegularReferenceValue (hl n) _ _ _ _ _ _ _).aestronglyMeasurable).mpr (hn m).1,(hn m).2⟩)
  have hbase := HF ρ ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩
  let Z n := ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ z,F n m z*E ∂μ n)
  have hZ (n) : Z n=E*∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ z,F n m z ∂μ n) := by
    unfold Z
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [integral_mul_const]
    ring
  let V n := ∑' m : ℤ,(crossoverGaussianWindingWeight (T n) m:ℂ)*((-1:ℂ)^m*∫ z,F n m z*M n m z ∂μ n)
  change Tendsto (fun n ↦ V n-Z n) atTop (𝓝 0) at hwgt
  have hZlim : Tendsto Z atTop (𝓝 (crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ)) :=
    hbase.congr (fun n ↦ (hZ n).symm)
  simpa only [sub_add_cancel,zero_add] using hwgt.add hZlim

end NHBandPoisson
