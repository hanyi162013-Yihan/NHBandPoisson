module

public import NHBandPoisson.CrossoverArcGaussianCompanionMoments

/-! The product of the true background and the true companion has a
Gaussian-summable weighted second moment, without independence. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

theorem exists_eventually_integral_sq_crossoverArcPhysicalCompanionProduct_winding_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (a : ∀ j,Fin (l j+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ ρ∈Ioc 0 r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let W := ((k j+1:ℕ):ℝ)
      let ν := crossoverGaussianBlockLaw (l j+1)
      let L := crossoverArcCutPhysicalBackground (l:=l j) ρ (k j) m
      let F := crossoverArcCutGaussianCompanion ρ (k j) m w d (a j)
      let H x := ‖L x*F x‖^2
      Integrable H (ν.prod ν) ∧
        crossoverRankOneReferenceWindingWeight 0 W (l j+1) m*(∫ x,H x ∂ν.prod ν)≤
          K*crossoverGaussianWindingWeight (3*(τ+1)) m := by
  let A := τ+1
  have hA : 0<A := by unfold A; positivity
  obtain ⟨r₁,K,hr₁,hK,N,H⟩ := exists_integral_norm_pow_crossoverArcCutPhysicalBackground_winding_le
    (p:=4) (by decide) hA
  obtain ⟨r₂,M,hr₂,hM,G⟩ := exists_eventually_integral_pow_crossoverArcCutGaussianCompanion_le
    l k hl hk hRatio w d a hB ha (n:=2) (by decide)
  refine ⟨min r₁ r₂,K+M,lt_min hr₁ hr₂,add_pos hK hM,?_⟩
  intro ρ hρ
  filter_upwards [hk.eventually_ge_atTop N,hRatio.eventually_le_const (lt_add_one τ),
    G ρ (hρ.2.trans (min_le_right _ _))] with j hj hAsp hG m
  let W := ((k j+1:ℕ):ℝ)
  let Z := ((l j+1:ℕ):ℝ)
  let ν := crossoverGaussianBlockLaw (l j+1)
  let L := crossoverArcCutPhysicalBackground (l:=l j) ρ (k j) m
  let F := crossoverArcCutGaussianCompanion ρ (k j) m w d (a j)
  let v := crossoverRankOneReferenceWindingWeight 0 W (l j+1) m
  let q := crossoverGaussianWindingWeight (3*A) m
  have hW : 0<W := by unfold W; positivity
  have hZ : 0<Z := by unfold Z; positivity
  have hAZ : Z/W≤A := by simpa only [A,Z,W,Nat.cast_add_one] using hAsp
  obtain ⟨hiL,hbL⟩ := H (k j) hj (l j) (hl j) hAZ m ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  obtain ⟨hiF,hbF⟩ := hG m
  have hF : Measurable F := by
    have he : F=(fun x ↦ crossoverArcCenterRegularReferenceValue ρ (k j) (k j+1) w d m (a j)
        (crossoverArcGaussianCompanionCoordinates (k j+1) x)) := funext (crossoverArcCutGaussianCompanion_eq_regular _ _ _ _ _ _)
    rw [he]
    exact (measurable_crossoverArcCenterRegularReferenceValue (hl j) _ _ _ _ _ _ _).comp
      (continuous_crossoverArcGaussianCompanionCoordinates _).measurable
  have hL := measurable_crossoverArcCutPhysicalBackground (hl j) ρ (k j) m
  have hD x : ‖L x*F x‖^2≤‖L x‖^4+‖F x‖^4 := by
    rw [norm_mul,mul_pow]
    nlinarith only [sq_nonneg (‖L x‖^2-‖F x‖^2),sq_nonneg (‖L x‖^2),sq_nonneg (‖F x‖^2)]
  have hiD : Integrable (fun x ↦ ‖L x‖^4+‖F x‖^4) (ν.prod ν) := hiL.add hiF
  have hi : Integrable (fun x ↦ ‖L x*F x‖^2) (ν.prod ν) := hiD.mono'
    (((hL.mul hF).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD x)
  have hv : 0≤v := (Real.exp_pos _).le
  have hvq : v≤q := by
    unfold v q
    rw [crossoverRankOneReferenceWindingWeight_eq 0 W (l j+1) m (by norm_num) hW (Nat.zero_lt_succ _)]
    apply crossoverGaussianWindingWeight_mono_time
    · positivity
    · change 3*(Z/W)/(2*(1-0))≤3*A
      linarith only [hAZ,hA]
  refine ⟨hi,?_⟩
  change v*(_ : ℝ)≤(K+M)*q
  apply (mul_le_mul_of_nonneg_left (integral_mono hi hiD hD) hv).trans
  rw [integral_add hiL hiF,mul_add,add_mul]
  exact add_le_add hbL ((mul_le_mul_of_nonneg_left hbF hv).trans ((mul_le_mul_of_nonneg_right hvq hM.le).trans_eq (mul_comm q M)))

end NHBandPoisson
