module

public import NHBandPoisson.CrossoverCompactDefectHaarTail

/-! After cutting the closing increment, the damaged and retained group
coordinates are independent product Haar laws. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin k)

section FiniteRing

variable {n : ℕ} (D : Finset (Fin (n + 1))) (hD : Fin.last n ∈ D)

def crossoverCompactClosedFreeBadIndex (i : D.erase (Fin.last n)) : Fin n :=
  i.val.castPred (Finset.mem_erase.mp i.property).1

def crossoverCompactClosedFreeGoodIndex (i : {i : Fin (n + 1) // i ∉ D}) : Fin n :=
  i.val.castPred (fun h => i.property (h.symm ▸ hD))

private theorem castSucc_crossoverCompactClosedFreeBadIndex (i : D.erase (Fin.last n)) :
    (crossoverCompactClosedFreeBadIndex D i).castSucc = i.val := by
  exact Fin.ext rfl

private theorem castSucc_crossoverCompactClosedFreeGoodIndex (i : {i : Fin (n + 1) // i ∉ D}) :
    (crossoverCompactClosedFreeGoodIndex D hD i).castSucc = i.val := by
  exact Fin.ext rfl

private def crossoverCompactClosedSectorIndex :
    ((D.erase (Fin.last n)) ⊕ {i : Fin (n + 1) // i ∉ D}) ≃ Fin n where
  toFun := Sum.elim (crossoverCompactClosedFreeBadIndex D) (crossoverCompactClosedFreeGoodIndex D hD)
  invFun j := if h : j.castSucc ∈ D then
    .inl ⟨j.castSucc,Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,h⟩⟩
    else .inr ⟨j.castSucc,h⟩
  left_inv := by
    intro i
    cases i with
    | inl i =>
      change (if h : (crossoverCompactClosedFreeBadIndex D i).castSucc ∈ D then _ else _) = _
      have he := castSucc_crossoverCompactClosedFreeBadIndex D i
      simp only [he, dite_eq_left (Finset.mem_erase.mp i.property).2]
      exact congrArg Sum.inl (Subtype.ext he)
    | inr i =>
      change (if h : (crossoverCompactClosedFreeGoodIndex D hD i).castSucc ∈ D then _ else _) = _
      have he := castSucc_crossoverCompactClosedFreeGoodIndex D hD i
      simp only [he, dite_eq_right i.property]
      exact congrArg Sum.inr (Subtype.ext he)
  right_inv := by
    intro i
    dsimp only
    split_ifs <;> exact Fin.ext rfl

theorem measurePreserving_crossoverCompactClosedSectorCoordinates (k : ℕ) :
    MeasurePreserving
      (fun x : Fin n → U[k] => ((fun i : D.erase (Fin.last n) => x (crossoverCompactClosedFreeBadIndex D i)),
        (fun i : {i : Fin (n+1) // i ∉ D} => x (crossoverCompactClosedFreeGoodIndex D hD i))))
      (Measure.pi (fun _ : Fin n => complexUnitaryHaar (Fin k)))
      ((Measure.pi (fun _ : D.erase (Fin.last n) => complexUnitaryHaar (Fin k))).prod
        (Measure.pi (fun _ : {i : Fin (n+1) // i ∉ D} => complexUnitaryHaar (Fin k)))) := by
  let e := crossoverCompactClosedSectorIndex D hD
  let μ := complexUnitaryHaar (Fin k)
  let α : (D.erase (Fin.last n)) ⊕ {i : Fin (n+1) // i ∉ D} → Type := fun _ => U[k]
  let β : Fin n → Type := fun _ => U[k]
  let M := (MeasurableEquiv.piCongrLeft β e).symm
  let E := MeasurableEquiv.sumPiEquivProdPi α
  have hm := (measurePreserving_sumPiEquivProdPi (fun _ => μ)).comp (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e).symm
  convert hm using 1
  funext x
  apply Prod.ext
  · funext i
    change x (crossoverCompactClosedFreeBadIndex D i) = M x (Sum.inl i)
    have he := congrFun ((MeasurableEquiv.piCongrLeft β e).apply_symm_apply x) (e (.inl i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply] at he
    exact he.symm
  · funext i
    change x (crossoverCompactClosedFreeGoodIndex D hD i) = M x (Sum.inr i)
    have he := congrFun ((MeasurableEquiv.piCongrLeft β e).apply_symm_apply x) (e (.inr i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply] at he
    exact he.symm

theorem lintegral_crossoverCompactClosedSectorCoordinates_mul (k : ℕ)
    (f : ((D.erase (Fin.last n)) → U[k]) → ℝ≥0∞) (hf : Measurable f)
    (g : ({i : Fin (n+1) // i ∉ D} → U[k]) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : Fin n → U[k], f (fun i => x (crossoverCompactClosedFreeBadIndex D i)) *
      g (fun i => x (crossoverCompactClosedFreeGoodIndex D hD i))
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) =
      (∫⁻ z, f z ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) *
        (∫⁻ z, g z ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) := by
  let F (p : ((D.erase (Fin.last n)) → U[k]) × ({i : Fin (n+1) // i ∉ D} → U[k])) := f p.1 * g p.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [show (∫⁻ x : Fin n → U[k], f (fun i => x (crossoverCompactClosedFreeBadIndex D i)) *
      g (fun i => x (crossoverCompactClosedFreeGoodIndex D hD i))
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) = _ from
    (measurePreserving_crossoverCompactClosedSectorCoordinates D hD k).lintegral_comp hF]
  exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable

end FiniteRing

end NHBandPoisson
