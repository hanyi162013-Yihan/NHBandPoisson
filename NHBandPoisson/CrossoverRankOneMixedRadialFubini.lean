module

public import NHBandPoisson.CrossoverRankOneMixedRadialMean
public import NHBandPoisson.CrossoverRankOneMixedSpecialDefectAngular

/-! Fubini integrates the retained radials at the test energy before
bounding the integral in the damaged radials. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "P" => X × Fin l
local notation "A" => P ⊕ X
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOnePhysicalMixedRadialIntegrand (k : ℕ) (a z : ℂ) (b y : J→ℝ)
    (Q : Matrix A P ℂ) (r : J→ℝ) : ℂ :=
  (∏ i : J, (((‖z‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(r i:ℂ))^k)*
    crossoverRankOneMixedSiteDeterminant b y a z Q (fun i ↦ (r i:ℂ))

theorem integrable_crossoverRankOnePhysicalMixedRadialIntegrand
    (k : ℕ) (a z : ℂ) (b y : J→ℝ) (Q : Matrix A P ℂ) :
    Integrable (crossoverRankOnePhysicalMixedRadialIntegrand k a z b y Q)
      (Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))) := by
  obtain ⟨u,v,hD⟩ := exists_crossoverRankOneMixedSiteMatrix_eq_rankOne b y a z Q
  let W := (k+1:ℝ)
  let q := ((‖z‖^2:ℝ):ℂ)
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let w (i : J) (x : ℝ) := (q+T i*(x:ℂ))^k
  let r (_ : J) (x : ℝ) := (x:ℂ)
  let B := crossoverRankOneSiteMatrix b y a Q 0+crossoverScalarSourceShift (z-a)
  have hW : 0<W := by unfold W; positivity
  letI : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure hW
  have hScale := measurePreserving_crossoverUnitExpScale hW
  have hFactor (p : ℕ) (i : J) : Integrable (fun x : ℝ ↦ w i x*(x:ℂ)^p) (expMeasure W) := by
    let f : ℝ ≃ᵐ ℝ :=
      { toFun := fun x ↦ x/W
        invFun := fun x ↦ x*W
        left_inv := fun x ↦ div_mul_cancel₀ _ hW.ne'
        right_inv := fun x ↦ mul_div_cancel_right₀ _ hW.ne'
        measurable_toFun := measurable_id.div_const _
        measurable_invFun := measurable_id.mul_const _ }
    apply (hScale.integrable_comp_emb f.measurableEmbedding).mp
    exact integrable_crossoverRankOneRadialMoment k p W q (T i)
  have hF := integrable_weightedRankOneDet (fun _ : J ↦ expMeasure W) B u v w r
    (fun i ↦ by simpa only [pow_zero,mul_one] using hFactor 0 i)
    (fun i ↦ by simpa only [pow_one,r] using hFactor 1 i)
  apply hF.congr
  exact ae_of_all _ (fun x ↦ by
    unfold crossoverRankOnePhysicalMixedRadialIntegrand crossoverRankOneMixedSiteDeterminant
    rw [hD (fun i ↦ (x i:ℂ))])

set_option maxHeartbeats 2300000 in
theorem ofReal_norm_integral_crossoverRankOnePhysicalMixedRadialIntegrand_le
    (D : Finset J) (k : ℕ) (a z₀ : ℂ) (b y : J→ℝ) (Q₀ : Matrix A P ℂ)
    (h₀ : ∀ i∈crossoverRegularScalarEdges D, crossoverRankOneRadialMoment k 0 (k+1:ℝ)
      ((‖z₀‖^2:ℝ):ℂ) (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0) :
    ENNReal.ofReal ‖∫ x,crossoverRankOnePhysicalMixedRadialIntegrand k a z₀ b y Q₀ x
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))‖ ≤
      crossoverRankOneMixedSpecialDefectAngularDensity D k a z₀ b y Q₀ := by
  let B := crossoverRegularScalarEdges D
  let E := crossoverRankOneRadialDefectSites D
  let W := (k+1:ℝ)
  letI : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
  let ν := Measure.pi (fun _ : J ↦ expMeasure W)
  let νB := Measure.pi (fun _ : B ↦ expMeasure W)
  let νE := Measure.pi (fun _ : E ↦ expMeasure W)
  have hBE (i : J) : (¬i∈B) ↔ i∈E := by
    simp only [B,E,crossoverRegularScalarEdges,crossoverRankOneRadialDefectSites,Finset.mem_filter,
      Finset.mem_univ,true_and,not_and_or,not_not]
  let j : {i : J // ¬i∈B} ≃ E := Equiv.subtypeEquivRight hBE
  let f : (J → ℝ) ≃ᵐ (B → ℝ) × ({i : J // ¬i∈B} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J ↦ ℝ) (fun i : J ↦ i∈B)
  let g := MeasurableEquiv.piCongrLeft (fun _ : E ↦ ℝ) j
  let e := f.trans ((MeasurableEquiv.refl (B → ℝ)).prodCongr g)
  have hf : MeasurePreserving f ν (νB.prod (Measure.pi fun _ : {i : J // ¬i∈B} ↦ expMeasure W)) := by
    unfold f ν νB
    convert measurePreserving_piEquivPiSubtypeProd (α:=fun _ : J ↦ ℝ)
      (fun _ : J ↦ expMeasure W) (fun i : J ↦ i∈B) using 1
    congr 2
    exact Subsingleton.elim _ _
  have hg : MeasurePreserving g (Measure.pi fun _ : {i : J // ¬i∈B} ↦ expMeasure W) νE :=
    measurePreserving_piCongrLeft (fun _ ↦ expMeasure W) j
  have he : MeasurePreserving e ν (νB.prod νE) := ((MeasurePreserving.id νB).prod hg).comp hf
  have hB (x : B → ℝ) (z : E → ℝ) (i : B) : e.symm (x,z) i.val=x i := by
    exact congrFun (congrArg Prod.fst (e.apply_symm_apply (x,z))) i
  have hE (x : B → ℝ) (z : E → ℝ) (i : E) : e.symm (x,z) i.val=z i := by
    have h := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,z))) i
    change g ((f (e.symm (x,z))).2) i=z i at h
    rw [← j.apply_symm_apply i, MeasurableEquiv.piCongrLeft_apply_apply, j.apply_symm_apply] at h
    exact h
  have hDisj : Disjoint B E := Finset.disjoint_left.mpr (fun i hi hz ↦ (hBE i).mpr hz hi)
  have hUnion : B∪E=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases hi : i∈B
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ ((hBE i).mp hi)
  let F := crossoverRankOnePhysicalMixedRadialIntegrand k a z₀ b y Q₀
  let G := F ∘ e.symm
  have hG : Integrable G (νB.prod νE) :=
    (he.symm e).integrable_comp_of_integrable (integrable_crossoverRankOnePhysicalMixedRadialIntegrand k a z₀ b y Q₀)
  let w (i : J) (x : ℝ) := (((‖z₀‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(x:ℂ))^k
  let det (R : J → ℂ) := crossoverRankOneMixedSiteDeterminant b y a z₀ Q₀ R
  let v (z : E → ℝ) := crossoverRankOneReplaceRadials E (fun i ↦ (z i:ℂ)) 0
  have hEntry (x : B → ℝ) (z : E → ℝ) :
      (fun i ↦ (e.symm (x,z) i:ℂ)) =
        crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z) := by
    funext i
    by_cases hi : i∈B
    · rw [crossoverRankOneReplaceRadials,dite_eq_left hi,← hB x z ⟨i,hi⟩]
    · let ie : E := ⟨i,(hBE i).mp hi⟩
      rw [crossoverRankOneReplaceRadials,dite_eq_right hi,show v z i=(z ie:ℂ) by
        unfold v; rw [crossoverRankOneReplaceRadials,dite_eq_left ie.property],← hE x z ie]
  have hWeight (x : B → ℝ) (z : E → ℝ) :
      (∏ i : J, w i (e.symm (x,z) i)) =
        (∏ i : E, w i.val (z i))*(∏ i : B, w i.val (x i)) := by
    simp_rw [← hB x z,← hE x z]
    let ψ (i : J) := w i (e.symm (x,z) i)
    change (∏ i : J, ψ i)=(∏ i : E, ψ i.val)*(∏ i : B, ψ i.val)
    rw [mul_comm,Finset.prod_coe_sort (s:=B) (f:=ψ),Finset.prod_coe_sort (s:=E) (f:=ψ),
      ← Finset.prod_union hDisj,hUnion]
  have hG' (x : B → ℝ) (z : E → ℝ) :
      G (x,z)= (∏ i : E, w i.val (z i))*((∏ i : B, w i.val (x i))*
        det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z))) := by
    unfold G F
    simp only [Function.comp_apply,crossoverRankOnePhysicalMixedRadialIntegrand]
    change (∏ i : J, w i (e.symm (x,z) i))*det (fun i ↦ (e.symm (x,z) i:ℂ))=_
    rw [hEntry,hWeight,mul_assoc]
  let K (z : E → ℝ) := ∫ x : B → ℝ, G (x,z) ∂νB
  have hK (z : E → ℝ) :
      K z=(∏ i : E, w i.val (z i))*(∫ x : B → ℝ, (∏ i : B, w i.val (x i))*
        det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z)) ∂νB) := by
    unfold K
    simp_rw [hG',integral_const_mul]
  change ENNReal.ofReal ‖∫ x,F x ∂ν‖≤_
  rw [← (he.symm e).integral_comp',show (∫ u,F (e.symm u) ∂νB.prod νE)=∫ z,K z ∂νE
    from integral_prod_symm G hG]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm K)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hG.integral_prod_right.norm
    (ae_of_all _ (fun _ ↦ norm_nonneg _))]
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let q := ((‖z₀‖^2:ℝ):ℂ)
  let M₀ (i : J) := crossoverRankOneRadialMoment k 0 W q (T i)
  have hW : 0<W := by unfold W; positivity
  have hExact (z : E→ℝ) : K z=
      (∏ i : B,M₀ i.val)*((∏ i : E,w i.val (z i))*
        det (crossoverRankOneMixedRadialField D k (‖z₀‖^2) y (v z))) := by
    have h := integral_crossoverRankOneMixedSiteDeterminant_eq_mean_on b y a z₀ Q₀ B (v z) k W hW h₀
    dsimp only at h
    rw [hK]
    change (∏ i : E,w i.val (z i))*(∫ x : B→ℝ,(∏ i : B,w i.val (x i))*
        det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z)) ∂νB)=_
    rw [h]
    have hRad : crossoverRankOneReplaceRadials B
        (fun i ↦ crossoverRankOneRadialMoment k 1 W q (T i.val)/M₀ i.val) (v z)=
        crossoverRankOneMixedRadialField D k (‖z₀‖^2) y (v z) := by
      funext i
      have hIE : i∈E ↔ (Prev i∈D ∨ i∈D) := by
        simp only [E,crossoverRankOneRadialDefectSites,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases hi : i∈B
      · have hI : ¬(Prev i∈D ∨ i∈D) := fun hz ↦ (hBE i).mpr (hIE.mpr hz) hi
        simp only [crossoverRankOneReplaceRadials,dite_eq_left hi,crossoverRankOneMixedRadialField,
          ite_eq_right hI,crossoverRankOneRadialMeanField,M₀,T,q,W]
      · have hI : Prev i∈D ∨ i∈D := hIE.mp ((hBE i).mp hi)
        simp only [crossoverRankOneReplaceRadials,dite_eq_right hi,crossoverRankOneMixedRadialField,ite_eq_left hI]
    rw [hRad]
    ring
  change (∫⁻ z : E→ℝ,ENNReal.ofReal ‖K z‖ ∂νE)=_
  simp_rw [hExact,norm_mul,ENNReal.ofReal_mul (norm_nonneg (∏ i : B,M₀ i.val))]
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold crossoverRankOneMixedSpecialDefectAngularDensity crossoverRankOneMixedSpecialDefectRadialIntegral
  change ENNReal.ofReal ‖∏ i : B,M₀ i.val‖ * _ = ENNReal.ofReal ‖∏ i∈B,M₀ i‖ * _
  rw [Finset.prod_coe_sort (s:=B) (f:=M₀)]
  congr 1
  apply lintegral_congr
  intro z
  simp only [norm_prod,norm_pow,ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) _),w,det,v,E]

end NHBandPoisson
