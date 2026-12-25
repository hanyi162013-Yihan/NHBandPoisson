module

public import NHBandPoisson.CrossoverRankOnePhysicalRegularRadials

/-! Integrating the defect variables after the regular variables
gives the full signed radial integral. Its absolute value is
bounded by the mixed radial absolute density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => ((X × Fin l) ⊕ X)
local notation "I" => J × X
local notation "S" => I ⊕ I
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOnePhysicalRadialIntegrand (k : ℕ) (a : ℂ) (b y : J → ℝ)
    (Q₀ : Matrix A (X × Fin l) ℂ) (x : J → ℝ) : ℂ :=
  (∏ i : J, (((‖a‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(x i:ℂ))^k)*
    crossoverRankOneSiteDeterminant b y a Q₀ (fun i ↦ (x i:ℂ))

theorem integrable_crossoverRankOnePhysicalRadialIntegrand
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    (Q₀ : Matrix A (X × Fin l) ℂ)
    (hQ₀ : Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ)
    (k : ℕ) (a : ℂ) :
    Integrable (crossoverRankOnePhysicalRadialIntegrand k a b y Q₀)
      (Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))) := by
  obtain ⟨P,Q,H⟩ := exists_crossoverRankOneSiteDeterminant_eq_canonical_border_of_unitary b y m hy Q₀ hQ₀
  let W := (k+1:ℝ)
  let q := ((‖a‖^2:ℝ):ℂ)
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let w (i : J) (x : ℝ) := (q+T i*(x:ℂ))^k
  let r (_ : J) (x : ℝ) := (x:ℂ)
  let B := crossoverRankOneLocalBorder b y 0 a P Q
  let u (i : J) : S ⊕ Fin 2 → ℂ := crossoverRankOneBorderRadialColumn i
  let C := ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)
  have hW : 0<W := by unfold W; positivity
  letI : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure hW
  have hScale := measurePreserving_crossoverUnitExpScale hW
  have hFactor (p : ℕ) (i : J) :
      Integrable (fun x : ℝ ↦ w i x*(x:ℂ)^p) (expMeasure W) := by
    let f : ℝ ≃ᵐ ℝ :=
      { toFun := fun x ↦ x/W
        invFun := fun x ↦ x*W
        left_inv := fun x ↦ div_mul_cancel₀ _ hW.ne'
        right_inv := fun x ↦ mul_div_cancel_right₀ _ hW.ne'
        measurable_toFun := measurable_id.div_const _
        measurable_invFun := measurable_id.mul_const _ }
    apply (hScale.integrable_comp_emb f.measurableEmbedding).mp
    exact integrable_crossoverRankOneRadialMoment k p W q (T i)
  have hF := integrable_weightedRankOneDet (fun _ : J ↦ expMeasure W) B u u w r
    (fun i ↦ by simpa only [pow_zero,mul_one] using hFactor 0 i)
    (fun i ↦ by simpa only [pow_one,r] using hFactor 1 i)
  apply (hF.const_mul C).congr
  apply ae_of_all
  intro x
  let R : J → ℂ := fun i ↦ (x i:ℂ)
  have hR := crossoverRankOneLocalBorder_replaceRadials b y a P Q Finset.univ 0 (fun i ↦ R i.val)
  have hRep (f : J → ℂ) :
      crossoverRankOneReplaceRadials Finset.univ (fun i ↦ f i.val) 0=f := by
    funext i
    simp [crossoverRankOneReplaceRadials]
  have hZ : crossoverRankOneReplaceRadials (Finset.univ : Finset J) 0 0=0 := hRep (0:J → ℂ)
  rw [hRep R,hZ] at hR
  rw [Finset.sum_coe_sort (s:=Finset.univ)
    (f:=fun i : J ↦ R i • vecMulVec (crossoverRankOneBorderRadialColumn i)
      (crossoverRankOneBorderRadialColumn i))] at hR
  change C*((∏ i : J, w i (x i))*(B+∑ i : J, R i • vecMulVec (u i) (u i)).det) =
    (∏ i : J, w i (x i))*crossoverRankOneSiteDeterminant b y a Q₀ R
  rw [← show crossoverRankOneLocalBorder b y R a P Q=_ from hR, (H R a).2,← (H R a).1]
  ring

theorem crossoverRankOnePhysicalRegularRadialIntegral_eq_integral_full
    (k : ℕ) (a : ℂ) (b y : J → ℝ) (Q₀ : Matrix A (X × Fin l) ℂ) :
    crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀ =
      ∫ x, crossoverRankOnePhysicalRadialIntegrand k a b y Q₀ x
        ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ)) := by
  let U : Finset J := Finset.univ
  let e : U ≃ J :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i,Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let W := (k+1:ℝ)
  letI : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
  rw [← (measurePreserving_piCongrLeft (α:=fun _ : J ↦ ℝ) (fun _ : J ↦ expMeasure W) e).integral_comp']
  unfold crossoverRankOnePhysicalRegularRadialIntegral
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  have hx : crossoverRankOneReplaceRadials U (fun i ↦ (x i:ℂ)) 0 =
      fun i ↦ (MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e x i:ℂ) := by
    funext i
    rw [crossoverRankOneReplaceRadials,dite_eq_left (Finset.mem_univ i)]
    change (x (e.symm i):ℂ)=_
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : J ↦ ℝ) e x (e.symm i)
    rw [e.apply_symm_apply] at h
    exact congrArg Complex.ofReal h.symm
  unfold crossoverRankOnePhysicalRadialIntegrand
  rw [hx]
  congr 1
  rw [← e.prod_comp (fun i ↦
    (((‖a‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*
      (MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e x i:ℂ))^k)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

set_option maxHeartbeats 1800000 in
theorem ofReal_norm_crossoverRankOnePhysicalRegularRadialIntegral_le_mixed
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    (Q₀ : Matrix A (X × Fin l) ℂ)
    (hQ₀ : Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ)
    (D : Finset J) (k : ℕ) (a : ℂ) :
    ENNReal.ofReal ‖crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀‖ ≤
      crossoverRankOnePhysicalMixedRadialAbsolute D k a b y Q₀ := by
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
  let F := crossoverRankOnePhysicalRadialIntegrand k a b y Q₀
  let G := F ∘ e.symm
  have hG : Integrable G (νB.prod νE) :=
    (he.symm e).integrable_comp_of_integrable (integrable_crossoverRankOnePhysicalRadialIntegrand b y m hy Q₀ hQ₀ k a)
  let w (i : J) (x : ℝ) := (((‖a‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(x:ℂ))^k
  let det (R : J → ℂ) := crossoverRankOneSiteDeterminant b y a Q₀ R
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
    simp only [Function.comp_apply,crossoverRankOnePhysicalRadialIntegrand]
    change (∏ i : J, w i (e.symm (x,z) i))*det (fun i ↦ (e.symm (x,z) i:ℂ))=_
    rw [hEntry,hWeight,mul_assoc]
  let K (z : E → ℝ) := ∫ x : B → ℝ, G (x,z) ∂νB
  have hK (z : E → ℝ) :
      K z=(∏ i : E, w i.val (z i))*(∫ x : B → ℝ, (∏ i : B, w i.val (x i))*
        det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z)) ∂νB) := by
    unfold K
    simp_rw [hG',integral_const_mul]
  rw [crossoverRankOnePhysicalRegularRadialIntegral_eq_integral_full]
  change ENNReal.ofReal ‖∫ x, F x ∂ν‖ ≤ _
  rw [← (he.symm e).integral_comp',show (∫ u, F (e.symm u) ∂νB.prod νE) = ∫ z, K z ∂νE
    from integral_prod_symm G hG]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm K)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hG.integral_prod_right.norm
    (ae_of_all _ (fun _ ↦ norm_nonneg _))]
  unfold crossoverRankOnePhysicalMixedRadialAbsolute
  exact lintegral_congr fun z ↦ congrArg (fun c : ℂ ↦ ENNReal.ofReal ‖c‖) (hK z)

end NHBandPoisson
