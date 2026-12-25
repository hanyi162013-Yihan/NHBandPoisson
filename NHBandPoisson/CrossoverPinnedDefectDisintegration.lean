module

public import NHBandPoisson.CrossoverDefectDroppedCoordinate

/-! In free coordinates on the two sum hyperplanes, the integrated
defect sites and the retained sites carry their product Lebesgue
measures. The last site is the common omitted coordinate. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem crossoverPinnedDefectSite_val_lt {n : ℕ} {i : Fin (n+1)} (h : i ≠ Fin.last n) :
    i.val < n :=
  lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun he ↦ h (Fin.ext he))

def crossoverPinnedDefectSiteEquiv {n : ℕ} (D : Finset (Fin (n+1))) :
    Fin n ≃ {i : Fin (n+1) // i ∈ D.erase (Fin.last n)} ⊕
      {i : Fin (n+1) // i ∉ insert (Fin.last n) D} where
  toFun i := if hi : i.castSucc ∈ D then
      .inl ⟨i.castSucc,Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,hi⟩⟩
    else .inr ⟨i.castSucc,fun h ↦ (Finset.mem_insert.mp h).elim (Fin.castSucc_ne_last i) hi⟩
  invFun := Sum.elim
    (fun i ↦ i.val.castLT (crossoverPinnedDefectSite_val_lt (Finset.ne_of_mem_erase i.property)))
    (fun i ↦ i.val.castLT (crossoverPinnedDefectSite_val_lt
      (fun h ↦ i.property (Finset.mem_insert.mpr (Or.inl h)))))
  left_inv i := by
    dsimp only
    split_ifs <;> rfl
  right_inv := by
    rintro (i | i)
    · have hi : i.val ∈ D := Finset.mem_of_mem_erase i.property
      have h : (i.val.castLT (crossoverPinnedDefectSite_val_lt (Finset.ne_of_mem_erase i.property))).castSucc = i.val :=
        Fin.ext rfl
      dsimp only [Sum.elim_inl]
      split_ifs with hD
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hD (by rw [h]; exact hi)).elim
    · have hi : i.val ∉ D := fun h ↦ i.property (Finset.mem_insert.mpr (Or.inr h))
      have h : (i.val.castLT (crossoverPinnedDefectSite_val_lt
        (fun h ↦ i.property (Finset.mem_insert.mpr (Or.inl h))))).castSucc = i.val := Fin.ext rfl
      dsimp only [Sum.elim_inr]
      split_ifs with hD
      · exact (hi (by rw [← h]; exact hD)).elim
      · exact congrArg Sum.inr (Subtype.ext h)

def crossoverPinnedDefectSplit {n : ℕ} (D : Finset (Fin (n+1))) :
    (Fin n → ℝ × ℝ) ≃ᵐ
      ((D.erase (Fin.last n)) → ℝ × ℝ) ×
        ({i : Fin (n+1) // i ∉ insert (Fin.last n) D} → ℝ × ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × ℝ) (crossoverPinnedDefectSiteEquiv D)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ × ℝ))

theorem volume_measurePreserving_crossoverPinnedDefectSplit {n : ℕ}
    (D : Finset (Fin (n+1))) :
    MeasurePreserving (crossoverPinnedDefectSplit D) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ ↦ ℝ × ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ × ℝ) (crossoverPinnedDefectSiteEquiv D))

/-- A pointwise absolute bound split over the defect pairs and the
two retained arrays integrates with exactly the corresponding
three Lebesgue volumes. -/
theorem lintegral_crossoverPinnedDefectSplit_le {n : ℕ} (D : Finset (Fin (n+1)))
    (J : (Fin n → ℝ × ℝ) → ℝ≥0∞) (M : ℝ≥0∞)
    (F : ((D.erase (Fin.last n)) → ℝ × ℝ) → ℝ≥0∞)
    (F₀ F₁ : ({i : Fin (n+1) // i ∉ insert (Fin.last n) D} → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (hF₀ : Measurable F₀) (hF₁ : Measurable F₁)
    (hJ : ∀ z, let p := crossoverPinnedDefectSplit D z
      J z ≤ M*F p.1*(F₀ (fun i ↦ (p.2 i).1)*F₁ (fun i ↦ (p.2 i).2))) :
    (∫⁻ z, J z) ≤ M*(∫⁻ x, F x)*(∫⁻ y, F₀ y)*(∫⁻ y, F₁ y) := by
  let Good := {i : Fin (n+1) // i ∉ insert (Fin.last n) D}
  let Bad := D.erase (Fin.last n)
  let G (y : Good → ℝ × ℝ) := F₀ (fun i ↦ (y i).1)*F₁ (fun i ↦ (y i).2)
  have hG : Measurable G := by
    apply Measurable.mul
    · exact hF₀.comp (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    · exact hF₁.comp (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  let V (z : (Bad → ℝ × ℝ) × (Good → ℝ × ℝ)) := M*F z.1*G z.2
  have hMF : Measurable (fun x ↦ M*F x) := measurable_const.mul hF
  have hV : Measurable V := (hMF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hGint : (∫⁻ y, G y) = (∫⁻ y, F₀ y)*(∫⁻ y, F₁ y) := by
    let T := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ Good
    have hT := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ Good
    have hP : Measurable (fun z : (Good → ℝ) × (Good → ℝ) ↦ F₀ z.1 * F₁ z.2) :=
      (hF₀.comp measurable_fst).mul (hF₁.comp measurable_snd)
    change (∫⁻ y, F₀ (T y).1*F₁ (T y).2) = _
    rw [hT.lintegral_comp hP]
    exact lintegral_prod_mul hF₀.aemeasurable hF₁.aemeasurable
  refine (lintegral_mono hJ).trans ?_
  change (∫⁻ z, V (crossoverPinnedDefectSplit D z)) ≤ _
  rw [(volume_measurePreserving_crossoverPinnedDefectSplit D).lintegral_comp hV]
  change (∫⁻ z : (Bad → ℝ × ℝ) × (Good → ℝ × ℝ), (M*F z.1)*G z.2
    ∂(volume : Measure (Bad → ℝ × ℝ)).prod volume) ≤ _
  rw [lintegral_prod_mul hMF.aemeasurable hG.aemeasurable,lintegral_const_mul'' _ hF.aemeasurable,hGint,
    ← mul_assoc]

end NHBandPoisson
