module

public import NHBandPoisson.CrossoverArcCompanionDefectIntegral
public import NHBandPoisson.CrossoverRankOneMixedAngularBound

/-! The regular-site moments give an exact partial integration formula for
the signed physical companion. The remaining integral allows arbitrary defect angles. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Prev" => Equiv.symm (finRotate (l+1))

theorem integrable_crossoverArcCenteredCompanionRadialIntegrand
    (k : ℕ) (b y : J → ℝ) (a g : J → ℂ) (w : ℂ) :
    Integrable (crossoverArcCenteredCompanionRadialIntegrand k b y a g w)
      (Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))) := by
  let W := (k+1:ℝ)
  have hW : 0 < W := by unfold W; positivity
  let : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure hW
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e := crossoverRadialScalingEquiv J W hW.ne'
  have he : MeasurePreserving e (Measure.pi (fun _ : J ↦ expMeasure 1))
      (Measure.pi (fun _ : J ↦ expMeasure W)) := measurePreserving_crossoverUnitExpScale_pi hW
  apply (he.integrable_comp_emb e.measurableEmbedding).mp
  let q (i : J) : ℂ := (‖a i+w*g i‖^2:ℝ)
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let f (i : J) (x : ℝ) := (q i+T i*(x/W:ℝ))^k
  let s (_ : J) (x : ℝ) := ((x/W:ℝ):ℂ)
  have h := integrable_weightedRankOneDet (fun _ : J ↦ expMeasure 1)
    (crossoverArcCenteredCompanionMatrix b y a g w 0) crossoverArcCompanionRadialColumn
    crossoverArcCompanionRadialColumn f s
    (fun i ↦ by simpa only [f,pow_zero,mul_one] using integrable_crossoverRankOneRadialMoment k 0 W (q i) (T i))
    (fun i ↦ by simpa only [f,s,pow_one] using integrable_crossoverRankOneRadialMoment k 1 W (q i) (T i))
  apply h.congr
  apply ae_of_all
  intro x
  change _ = (∏ i, f i (x i))*(crossoverArcCenteredCompanionMatrix b y a g w (fun i ↦ s i (x i))).det
  rw [crossoverArcCenteredCompanionMatrix_eq_rankOne b y a g w (fun i ↦ s i (x i))]

theorem integral_crossoverArcCenteredCompanionRadialIntegrand_split
    (D : Finset J) (k : ℕ) (b y : J → ℝ) (a mark : J → ℂ) (u : ℂ)
    (h₀ : ∀ i ∈ crossoverRegularScalarEdges D, crossoverArcCompanionRadialMoment k 0 a mark u y i ≠ 0) :
    let S := crossoverRankOneRadialDefectSites D
    let m := crossoverArcCompanionRadialMean k a mark u y
    let q (i : J) : ℂ := (‖a i+u*mark i‖^2:ℝ)
    let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
    (∫ x, crossoverArcCenteredCompanionRadialIntegrand k b y a mark u x
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))) =
      (∏ i∈crossoverRegularScalarEdges D, crossoverArcCompanionRadialMoment k 0 a mark u y i)*
        ∫ z : S → ℝ, (∏ i : S, (q i+T i*(z i:ℂ))^k)*
          (crossoverArcCenteredCompanionMatrix b y a mark u
            (crossoverRankOneReplaceRadials S (fun i ↦ (z i:ℂ)) m)).det
          ∂Measure.pi (fun _ : S ↦ expMeasure (k+1:ℝ)) := by
  dsimp only
  let B := crossoverRegularScalarEdges D
  let E := crossoverRankOneRadialDefectSites D
  let W := (k+1:ℝ)
  let : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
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
  let F := crossoverArcCenteredCompanionRadialIntegrand k b y a mark u
  let G := F ∘ e.symm
  have hG : Integrable G (νB.prod νE) :=
    (he.symm e).integrable_comp_of_integrable (integrable_crossoverArcCenteredCompanionRadialIntegrand k b y a mark u)
  let w (i : J) (x : ℝ) := (((‖a i+u*mark i‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (y (Prev i)) (y i)*(x:ℂ))^k
  let det (R : J → ℂ) := (crossoverArcCenteredCompanionMatrix b y a mark u R).det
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
    simp only [Function.comp_apply,crossoverArcCenteredCompanionRadialIntegrand]
    change (∏ i : J, w i (e.symm (x,z) i))*det (fun i ↦ (e.symm (x,z) i:ℂ))=_
    rw [hEntry,hWeight,mul_assoc]
  let K (z : E → ℝ) := ∫ x : B → ℝ, G (x,z) ∂νB
  have hK (z : E → ℝ) :
      K z=(∏ i : E, w i.val (z i))*(∫ x : B → ℝ, (∏ i : B, w i.val (x i))*
        det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z)) ∂νB) := by
    unfold K
    simp_rw [hG',integral_const_mul]
  let m := crossoverArcCompanionRadialMean k a mark u y
  let M₀ := crossoverArcCompanionRadialMoment k 0 a mark u y
  have hExact (z : E → ℝ) : K z =
      (∏ i∈B, M₀ i)*((∏ i : E, w i.val (z i))*
        det (crossoverRankOneReplaceRadials E (fun i ↦ (z i:ℂ)) m)) := by
    rw [hK]
    have h := integral_crossoverArcCenteredCompanionRadialRetained_eq_mean k b y a mark u B (v z) h₀
    dsimp only at h
    change (∏ i : E, w i.val (z i))*(∫ x : B → ℝ, (∏ i : B,w i.val (x i))*
      det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z)) ∂νB) = _
    rw [show (∫ x : B → ℝ, (∏ i : B,w i.val (x i))*
      det (crossoverRankOneReplaceRadials B (fun i ↦ (x i:ℂ)) (v z)) ∂νB) =
      (∏ i : B, M₀ i.val)*det (crossoverRankOneReplaceRadials B (fun i ↦ m i.val) (v z)) from h]
    have hR : crossoverRankOneReplaceRadials B (fun i ↦ m i.val) (v z) =
        crossoverRankOneReplaceRadials E (fun i ↦ (z i:ℂ)) m := by
      funext i
      by_cases hi : i ∈ B
      · have hiE : i ∉ E := fun h ↦ (hBE i).mpr h hi
        simp [crossoverRankOneReplaceRadials,hi,hiE]
      · have hiE : i ∈ E := (hBE i).mp hi
        simp [v,crossoverRankOneReplaceRadials,hi,hiE]
    rw [hR, Finset.prod_coe_sort (s:=B) (f:=M₀)]
    ring
  change (∫ x, F x ∂ν) = _
  rw [← (he.symm e).integral_comp',show (∫ u,F (e.symm u) ∂νB.prod νE) = ∫ z,K z ∂νE
    from integral_prod_symm G hG]
  simp_rw [hExact, integral_const_mul]
  rfl

theorem ofReal_norm_integral_crossoverArcCenteredCompanionRadialIntegrand_le
    (D : Finset J) (k : ℕ) (b y : J → ℝ) (a g : J → ℂ) (w : ℂ)
    (h₀ : ∀ i ∈ crossoverRegularScalarEdges D, crossoverArcCompanionRadialMoment k 0 a g w y i ≠ 0) :
    let z := (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/(ginibreFlatAugmentedSiteEdge (l+1) 0).det
    ENNReal.ofReal ‖z*∫ x, crossoverArcCenteredCompanionRadialIntegrand k b y a g w x
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))‖ ≤
      ENNReal.ofReal ‖∏ i∈crossoverRegularScalarEdges D, crossoverArcCompanionRadialMoment k 0 a g w y i‖*
        crossoverArcCompanionMixedDefectIntegral D k b y a g w := by
  intro z
  rw [integral_crossoverArcCenteredCompanionRadialIntegrand_split D k b y a g w h₀, mul_left_comm,
    norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  apply mul_le_mul' le_rfl
  rw [← integral_const_mul]
  unfold crossoverArcCompanionMixedDefectIntegral
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  apply lintegral_congr
  intro r
  simp only [← ofReal_norm, norm_mul, norm_prod, norm_pow, ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)]
  ring

end NHBandPoisson
