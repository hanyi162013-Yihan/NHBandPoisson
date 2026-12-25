module

public import NHBandPoisson.CrossoverCauchyPompeiu

/-! A finite set of singularities obstructs only finitely many radial
and circular slices in the complex area formula. -/

@[expose] public noncomputable section

open Complex MeasureTheory Metric Set
open scoped Interval

namespace NHBandPoisson

theorem finite_crossoverCauchyExceptionalAngles {S : Set ℂ} (hS : S.Finite) (h0 : (0:ℂ)∉S) :
    {θ : ℝ | θ∈Ioo (-Real.pi) Real.pi ∧ ∃ r≥0, circleMap 0 r θ∈S}.Finite := by
  let T (z : ℂ) := {θ : ℝ | θ∈Ioo (-Real.pi) Real.pi ∧ circleMap 0 ‖z‖ θ=z}
  have hT (z : ℂ) (hz : z∈S) : (T z).Finite := by
    have hz₀ : z≠0 := fun he ↦ h0 (he ▸ hz)
    have hP : -Real.pi≤Real.pi := by linarith [Real.pi_pos]
    have hI : Ioo (-Real.pi) Real.pi ⊆ uIoc (-Real.pi) Real.pi := by
      rw [uIoc_of_le hP]
      exact Ioo_subset_Ioc_self
    have hInj : (uIoc (-Real.pi) Real.pi).InjOn (circleMap 0 ‖z‖) :=
      injOn_circleMap_of_abs_sub_le (norm_ne_zero_iff.mpr hz₀) (by
        rw [abs_of_nonpos (by linarith [Real.pi_pos])]
        ring_nf
        exact le_rfl)
    apply Set.Subsingleton.finite
    intro a ha b hb
    exact hInj (hI ha.1) (hI hb.1) (ha.2.trans hb.2.symm)
  refine (hS.biUnion hT).subset ?_
  intro θ hθ
  rcases hθ with ⟨hθ, r, hr, hz⟩
  let z := circleMap 0 r θ
  have hNorm : ‖z‖=r := by unfold z; rw [norm_circleMap_zero,abs_of_nonneg hr]
  exact mem_iUnion₂.mpr ⟨z,hz,⟨hθ,by rw [hNorm]⟩⟩

theorem ae_crossoverCauchy_radial_avoids {S : Set ℂ} (hS : S.Finite) (h0 : (0:ℂ)∉S) :
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi),
      ∀ r≥0, circleMap 0 r θ∉S := by
  let E := {θ : ℝ | θ∈Ioo (-Real.pi) Real.pi ∧ ∃ r≥0, circleMap 0 r θ∈S}
  have hE : E.Finite := finite_crossoverCauchyExceptionalAngles hS h0
  have he : ∀ᵐ θ ∂(volume : Measure ℝ), θ∉E := by
    rw [ae_iff]
    rw [show {a : ℝ | ¬a∉E}=E by ext a; simp]
    exact hE.measure_zero _
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae he] with θ hθ hθ'
  exact fun r hr hz ↦ hθ' ⟨hθ,r,hr,hz⟩

theorem ae_crossoverCauchy_angular_avoids {S : Set ℂ} (hS : S.Finite) {R : ℝ} :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo (0:ℝ) R),
      ∀ θ, circleMap 0 r θ∉S := by
  have hE : (norm '' S).Finite := hS.image _
  have he : ∀ᵐ r ∂(volume : Measure ℝ), r∉norm '' S := by
    rw [ae_iff]
    rw [show {a : ℝ | ¬a∉norm '' S}=norm '' S by ext a; simp]
    exact hE.measure_zero _
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a:=0) (b:=R)),
    ae_restrict_of_ae he] with r hr h
  intro θ hθ
  apply h
  refine ⟨circleMap 0 r θ,hθ,?_⟩
  rw [norm_circleMap_zero,abs_of_nonneg hr.1.le]


theorem intervalIntegral_crossoverCauchy_slice
    {g : ℂ→ℂ} {S : Set ℂ} (hS : IsClosed S) (hg : ContDiffOn ℝ 1 g Sᶜ)
    {a b : ℝ} {γ γ' : ℝ→ℂ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ')
    (hAvoid : ∀ t∈uIcc a b, γ t∉S) :
    (∫ t in a..b, fderiv ℝ g (γ t) (γ' t))=g (γ b)-g (γ a) := by
  have hD : ContinuousOn (fderiv ℝ g) Sᶜ :=
    hg.continuousOn_fderiv_of_isOpen hS.isOpen_compl le_rfl
  have hCont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hAt : ContDiffAt ℝ 1 g (γ t) :=
      (hg _ (hAvoid t ht)).contDiffAt (hS.isOpen_compl.mem_nhds (hAvoid t ht))
    exact (hAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hγ t)
  · exact ((hD.comp hCont.continuousOn hAvoid).clm_apply hγ'.continuousOn).intervalIntegrable

theorem ae_integral_crossoverCauchy_radial_slice
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (h0 : (0:ℂ)∉S)
    (hg : ContDiffOn ℝ 1 g Sᶜ) {R : ℝ} (hR : 0<R)
    (hZero : ∀ z : ℂ, ‖z‖=R → g z=0) :
    ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi),
      (∫ r in Ioo (0:ℝ) R, fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ)) = -g 0 := by
  filter_upwards [ae_crossoverCauchy_radial_avoids hS h0] with θ hθ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hAvoid (t : ℝ) (ht : t∈uIcc (0:ℝ) R) : circleMap 0 t θ∉S := by
    rw [uIcc_of_le hR.le] at ht
    exact hθ t ht.1
  rw [intervalIntegral_crossoverCauchy_slice hS.isClosed hg
    (hasDerivAt_circleMap_zero_radius θ) continuous_const hAvoid]
  have hNorm : ‖circleMap 0 R θ‖=R := by rw [norm_circleMap_zero,abs_of_pos hR]
  rw [hZero _ hNorm,circleMap_zero_radius,zero_sub]
  rfl

theorem ae_integral_crossoverCauchy_angular_slice
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ) {R : ℝ} :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo (0:ℝ) R),
      (∫ θ in Ioo (-Real.pi) Real.pi,
        I*fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ*I))=0 := by
  filter_upwards [
    ae_crossoverCauchy_angular_avoids (R:=R) hS,
    ae_restrict_mem (measurableSet_Ioo (a:=0) (b:=R))] with r hr hR
  have hPoint (θ : ℝ) : I*fderiv ℝ g (circleMap 0 r θ) (circleMap 0 1 θ*I) =
      (I/(r:ℂ))*fderiv ℝ g (circleMap 0 r θ) (circleMap 0 r θ*I) := by
    let D := fderiv ℝ g (circleMap 0 r θ)
    have hArg : circleMap 0 r θ*I = r • (circleMap 0 1 θ*I) := by
      rw [circleMap_origin_eq_mul,Complex.real_smul,mul_assoc]
    change I*D (circleMap 0 1 θ*I)=(I/(r:ℂ))*D (circleMap 0 r θ*I)
    rw [hArg,D.map_smul,Complex.real_smul,← mul_assoc,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hR.1.ne')]
  simp_rw [hPoint]
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -Real.pi≤Real.pi by linarith [Real.pi_pos])]
  rw [intervalIntegral_crossoverCauchy_slice hS.isClosed hg (hasDerivAt_circleMap 0 r)
    ((continuous_circleMap _ _).mul_const _) (fun θ _ ↦ hr θ)]
  have hper := periodic_circleMap (0:ℂ) r (-Real.pi)
  rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hper
  rw [hper,sub_self,mul_zero]

end NHBandPoisson
