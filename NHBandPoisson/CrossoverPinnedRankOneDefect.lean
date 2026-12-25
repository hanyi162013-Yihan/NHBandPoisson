module

public import NHBandPoisson.CrossoverRankOneDefectDensity

/-! Pinned integration of the mixed rank-one density on a
specified nonempty defect sector. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverPinnedScalarPair {n : ℕ} (s : ℝ) (z : Fin n → ℝ × ℝ) : Fin (n+1) → ℝ × ℝ :=
  Fin.lastCases (crossoverPinnedLastPair s z) z

theorem sum_crossoverPinnedScalarPair_fst {n : ℕ} (s : ℝ) (z : Fin n → ℝ × ℝ) :
    (∑ i, (crossoverPinnedScalarPair s z i).1)=0 := by
  rw [Fin.sum_univ_castSucc]
  simp [crossoverPinnedScalarPair,crossoverPinnedLastPair]

theorem crossoverPinnedDefectSplit_pair_bad {n : ℕ} (s : ℝ) (D : Finset (Fin (n+1)))
    (z : Fin n → ℝ × ℝ) (i : D.erase (Fin.last n)) :
    (crossoverPinnedDefectSplit D z).1 i = crossoverPinnedScalarPair s z i.val := by
  let j := i.val.castLT (crossoverPinnedDefectSite_val_lt (Finset.ne_of_mem_erase i.property))
  let e := crossoverPinnedDefectSiteEquiv D
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × ℝ) e) z (Sum.inl i) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ × ℝ) z (e.symm (Sum.inl i))
  rw [e.apply_symm_apply] at h
  rw [h]
  change z j = Fin.lastCases (crossoverPinnedLastPair s z) z i.val
  rw [← show j.castSucc=i.val from Fin.ext rfl,Fin.lastCases_castSucc]

theorem crossoverPinnedDefectSplit_pair_good {n : ℕ} (s : ℝ) (D : Finset (Fin (n+1)))
    (z : Fin n → ℝ × ℝ) (i : {i : Fin (n+1) // i ∉ insert (Fin.last n) D}) :
    (crossoverPinnedDefectSplit D z).2 i = crossoverPinnedScalarPair s z i.val := by
  let j := i.val.castLT (crossoverPinnedDefectSite_val_lt
    (fun h ↦ i.property (Finset.mem_insert.mpr (Or.inl h))))
  let e := crossoverPinnedDefectSiteEquiv D
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × ℝ) e) z (Sum.inr i) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ ℝ × ℝ) z (e.symm (Sum.inr i))
  rw [e.apply_symm_apply] at h
  rw [h]
  change z j = Fin.lastCases (crossoverPinnedLastPair s z) z i.val
  rw [← show j.castSucc=i.val from Fin.ext rfl,Fin.lastCases_castSucc]

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "U₀" => (J × (Fin 1 × Fin 1))
local notation "S" => (U₀ ⊕ U₀)

def crossoverPinnedRankOneDefectSet (s ε : ℝ) (D : Finset J) : Set (Fin l → ℝ × ℝ) :=
  {z | let x := crossoverPinnedScalarPair s z
       (∀ i ∉ D, |(x i).1| ≤ ε ∧ |(x i).2| ≤ ε) ∧
       (∀ i ∈ D, ε ≤ |(x i).1| ∨ ε ≤ |(x i).2|) ∧
       (∀ i, |(x i).2| ≤ Real.pi)}

def crossoverPinnedRankOneDefectDensity (s ε : ℝ) (D : Finset J) (n : ℕ) (a : ℂ)
    (P : (Fin l → ℝ × ℝ) → Matrix S (Fin 2) ℂ)
    (Q : (Fin l → ℝ × ℝ) → Matrix (Fin 2) S ℂ)
    (f : (Fin l → ℝ × ℝ) → ℝ) : (Fin l → ℝ × ℝ) → ℝ≥0∞ :=
  (crossoverPinnedRankOneDefectSet s ε D).indicator fun z ↦
    crossoverRankOneDefectDensity (insert (Fin.last l) D) n a
      (Prod.fst ∘ crossoverPinnedScalarPair s z) (Prod.snd ∘ crossoverPinnedScalarPair s z)
      (P z) (Q z) (f z)

set_option maxHeartbeats 2800000 in
theorem exists_lintegral_crossoverPinnedRankOneDefectDensity_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ C K ρ c α : ℝ, 0<ε₀ ∧ 0<C ∧ 1≤K ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ c≤1 ∧ 0<α ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {l : ℕ}, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ ε ∈ Icc 0 ε₀, ∀ (D : Finset (Fin (l+1))) (s : ℝ),
      let U := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : (Fin l → ℝ × ℝ) → Matrix (U ⊕ U) (Fin 2) ℂ)
        (Q : (Fin l → ℝ × ℝ) → Matrix (Fin 2) (U ⊕ U) ℂ)
        (f : (Fin l → ℝ × ℝ) → ℝ),
      (∀ z, (P z)ᴴ*(P z)=1) → (∀ z, (Q z)*(Q z)ᴴ=1) →
      (∀ z, f z ≤ Real.exp (∑ i, |(crossoverPinnedScalarPair s z i).1|)) →
      let W := (n+1:ℝ)
      C ≤ α*W →
      let q := ‖a‖^2
      let E := insert (Fin.last l) D
      let A := crossoverRegularScalarEdges E
      let F₀ := ginibreAdjacentSumOn A (finRotate (l+1)) (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
      let F₁ := ginibreAdjacentSumOn A (finRotate (l+1)) (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
      (∫⁻ z, crossoverPinnedRankOneDefectDensity s ε D n a P Q f z) ≤ ENNReal.ofReal
        (C*K^E.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖ *
          (crossoverRadialGammaConstant n W q)^(l+1) *
          Real.exp (C*((l+1:ℕ):ℝ)*ρ^(n+1))) *
        (crossoverRetainedScalarLikelihood q c W C (-W) E F₀ *
          crossoverRetainedScalarLikelihood q c W C W E F₁ *
          crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε) := by
  obtain ⟨ε₀,C,K,ρ,c,α,hε₀,hC,hK,hρ,hρ₁,hc,hc₁,hα,N,H⟩ :=
    exists_crossoverRankOneDefectDensity_le hδ hδ₁
  refine ⟨ε₀,C,K,ρ,c,α,hε₀,hC,hK,hρ,hρ₁,hc,hc₁,hα,N,?_⟩
  intro n hn l hl a ha ε hε D s U P Q f hP hQ hf W hWidth q E A F₀ F₁
  let M := ENNReal.ofReal
    (C*K^E.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖ *
      (crossoverRadialGammaConstant n W q)^(l+1) *
      Real.exp (C*((l+1:ℕ):ℝ)*ρ^(n+1)))
  let V₀ := crossoverRetainedScalarExponent q c W C (-W) E F₀
  let V₁ := crossoverRetainedScalarExponent q c W C W E F₁
  let L₀ := fun x ↦ ENNReal.ofReal (Real.exp (V₀ x))
  let L₁ := fun x ↦ ENNReal.ofReal (Real.exp (V₁ x))
  let R := crossoverPinnedRankOneDefectDensity s ε D n a P Q f
  let p := Fin.last l
  have hW : 0 < W := by unfold W; positivity
  have hF₀ : Measurable F₀ := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_crossoverPositiveScalarRemainder q).comp
        ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp (ginibreAdjacentCoordinateMap _ _).continuous.measurable)
  have hF₁ : Measurable F₁ := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (measurable_crossoverCompactScalarRemainder q).comp
        ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp (ginibreAdjacentCoordinateMap _ _).continuous.measurable)
  have hL₀ : Measurable L₀ := (Real.continuous_exp.measurable.comp
    (measurable_crossoverRetainedScalarExponent _ _ _ _ _ _ _ hF₀)).ennreal_ofReal
  have hL₁ : Measurable L₁ := (Real.continuous_exp.measurable.comp
    (measurable_crossoverRetainedScalarExponent _ _ _ _ _ _ _ hF₁)).ennreal_ofReal
  have hSupp (z : Fin l → ℝ × ℝ) (hz : R z ≠ 0) : z ∈ crossoverPinnedRankOneDefectSet s ε D := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  have hSupp' (z : Fin l → ℝ × ℝ) (hz : R z ≠ 0) (hp : p ∈ D) :
      ε ≤ |(crossoverPinnedLastPair s z).1| ∨ ε ≤ |(crossoverPinnedLastPair s z).2| := by
    simpa only [p,crossoverPinnedScalarPair,Fin.lastCases_last] using (hSupp z hz).2.1 p hp
  have hPoint (z : Fin l → ℝ × ℝ) :
      let u := crossoverPinnedDefectSplit D z
      let x := crossoverPinnedLastPair s z
      let w (t : ℝ) := Real.exp (-3*(α*W)*crossoverDefectPenalty t+C*|t|)
      R z ≤ M*ENNReal.ofReal (w x.1*w x.2)*
        crossoverDefectCoordinateDensity (D.erase p) (α*W) C ε u.1*
        (L₀ (fun j ↦ (u.2 j).1)*L₁ (fun j ↦ (u.2 j).2)) := by
    intro u x w
    by_cases hz : z ∈ crossoverPinnedRankOneDefectSet s ε D
    · let v := crossoverPinnedScalarPair s z
      let b := Prod.fst ∘ v
      let y := Prod.snd ∘ v
      let g (x : ℝ) := -3*(α*W)*crossoverDefectPenalty x+C*|x|
      have hb : (∑ i, b i)=0 := sum_crossoverPinnedScalarPair_fst s z
      have hGood (i : Fin (l+1)) (hi : i ∉ E) : |b i| ≤ ε ∧ |y i| ≤ ε :=
        hz.1 i (fun h ↦ hi (Finset.mem_insert_of_mem h))
      have h := H n hn hl a ha ε hε.2 b y E hb hGood hz.2.2 (P z) (Q z) (hP z) (hQ z) (f z) (hf z)
      change crossoverRankOneDefectDensity E n a b y (P z) (Q z) (f z) ≤
        M*ENNReal.ofReal (Real.exp (V₀ (fun i ↦ b i.val)+V₁ (fun i ↦ y i.val)+
          ∑ i ∈ E, (g (b i)+g (y i)))) at h
      change (crossoverPinnedRankOneDefectSet s ε D).indicator _ z ≤ _
      rw [indicator_of_mem hz]
      refine h.trans_eq ?_
      have hBad (i : D.erase p) : u.1 i = v i.val := crossoverPinnedDefectSplit_pair_bad s D z i
      have hReg (i : {i : Fin (l+1) // i ∉ E}) : u.2 i = v i.val := crossoverPinnedDefectSplit_pair_good s D z i
      have hE : E = insert p (D.erase p) := by ext i; simp [E,p] <;> tauto
      have hp : p ∉ D.erase p := Finset.notMem_erase _ _
      have hSum : (∑ i ∈ E, (g (b i)+g (y i))) =
          (g x.1+g x.2)+∑ i : D.erase p, (g (u.1 i).1+g (u.1 i).2) := by
        rw [hE,Finset.sum_insert hp,← Finset.sum_coe_sort (s := D.erase p)
          (f := fun i ↦ g (b i)+g (y i))]
        have hLast : v p = x := Fin.lastCases_last
        simp only [hBad,b,y,Function.comp_apply,hLast]
      have hSupport : ∀ i : D.erase p, ε ≤ |(u.1 i).1| ∨ ε ≤ |(u.1 i).2| := by
        intro i
        rw [hBad]
        exact hz.2.1 _ (Finset.mem_of_mem_erase i.property)
      have hWeight : crossoverDefectCoordinateDensity (D.erase p) (α*W) C ε u.1 =
          ENNReal.ofReal (Real.exp (∑ i : D.erase p, (g (u.1 i).1+g (u.1 i).2))) := by
        unfold crossoverDefectCoordinateDensity
        rw [indicator_of_mem (show u.1 ∈ {z | ∀ i : D.erase p, ε ≤ |(z i).1| ∨ ε ≤ |(z i).2|}
          from hSupport),Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [hSum,hWeight]
      simp only [L₀,L₁,hReg,b,y,Function.comp_apply]
      change _ = M*ENNReal.ofReal (Real.exp (g x.1)*Real.exp (g x.2))*_ * _
      simp only [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      ac_rfl
    · change (crossoverPinnedRankOneDefectSet s ε D).indicator _ z ≤ _
      rw [indicator_of_notMem hz]
      exact zero_le
  have hInt := lintegral_crossoverPinnedDefectSector_le D R M (mul_nonneg hα.le hW.le) hC.le
    hWidth hε.1 L₀ L₁ hL₀ hL₁ hSupp' hPoint
  rw [lintegral_crossoverRetainedScalarExponent,lintegral_crossoverRetainedScalarExponent] at hInt
  change (∫⁻ z, R z) ≤ M*(crossoverRetainedScalarLikelihood q c W C (-W) E F₀ *
    crossoverRetainedScalarLikelihood q c W C W E F₁ *
    crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε)
  exact hInt.trans_eq (by ac_rfl)

end NHBandPoisson
