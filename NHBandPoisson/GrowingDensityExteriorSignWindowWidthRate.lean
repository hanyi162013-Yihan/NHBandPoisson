module

public import NHBandPoisson.GrowingDensitySignWindowExteriorMessages
public import NHBandPoisson.GrowingDensitySignWindowWidthRate

/-! Apply the uniform rate inside an arbitrary finite exterior,
using the positivity of the full conditional normalizer. -/

@[expose] public noncomputable section

open Filter Set Matrix
open scoped BigOperators Matrix

namespace NHBandPoisson

local notation "SignMatrix" => Matrix (Fin 2) (Fin 2) ℝ

theorem exists_growingDensity_fullSignWindow_widthRate {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ a>0, ∀ C≥0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ l r : ℕ, ∀ A₀ : Fin l → SignMatrix, ∀ C₀ : Fin r → SignMatrix,
      (∀ b i j,0≤A₀ b i j) → (∀ b i j,0≤C₀ b i j) →
      ∀ L R : Fin 2 → ℝ, (∀ i,0≤L i) → (∀ j,0≤R j) →
      ∀ (A : Fin k → SignMatrix) (T : SignMatrix) (D : Fin k → SignMatrix),
      (∀ b i j, |(Fin.append A (Fin.cons T D)) b i j-kernelReferenceTransfer q i j|≤
        C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q i j) →
      (0<∑ u,growingDensityTransferSignWeight L R
          (Fin.append (Fin.append A₀ A) (Fin.cons T (Fin.append D C₀))) u) →
      ∀ (f : Fin 2 → Fin 2 → ℝ) (B : ℝ), (∀ i j,|f i j|≤B) →
      |growingDensitySignWindowExpectation L R
        (Fin.append (Fin.append A₀ A) (Fin.cons T (Fin.append D C₀))) f -
          growingDensityPerronPairExpectation q f|≤20*B*(W:ℝ)^(-(1:ℝ)/40) := by
  obtain ⟨a,ha,hWindow⟩ := exists_growingDensity_actualSignWindow_widthRate hQ₀ hQ₁
  refine ⟨a,ha,fun C hC ↦ ?_⟩
  filter_upwards [hWindow C hC] with W hWindow
  intro k q hq l r A₀ C₀ hA₀ hC₀ L R hL hR A T D hTransfer hZ f B hB
  let L' := L ᵥ* (List.ofFn A₀).prod
  let R' := (List.ofFn C₀).prod *ᵥ R
  let T' := Fin.append A (Fin.cons T D)
  obtain ⟨hL',hR'⟩ := growingDensity_signWindow_messages_nonneg A₀ C₀ L R hL hR hA₀ hC₀
  have hZ' : 0<∑ u,growingDensityTransferSignWeight L' R' T' u := by
    have h := growingDensity_signWindow_sum_eq_exteriorMessages A₀ A T D C₀ L R (fun _ _ ↦ 1)
    simp only [growingDensitySignWindowPair,mul_one] at h
    exact h ▸ hZ
  have hLp : ∃ i,0<L' i := by
    by_contra h
    have h0 (i : Fin 2) : L' i=0 := le_antisymm (le_of_not_gt fun hi ↦ h ⟨i,hi⟩) (hL' i)
    simp [growingDensityTransferSignWeight,h0] at hZ'
  have hRp : ∃ i,0<R' i := by
    by_contra h
    have h0 (i : Fin 2) : R' i=0 := le_antisymm (le_of_not_gt fun hi ↦ h ⟨i,hi⟩) (hR' i)
    simp [growingDensityTransferSignWeight,h0] at hZ'
  rw [growingDensitySignWindowExpectation_eq_exteriorMessages A₀ A T D C₀ L R f]
  exact (hWindow q hq L' R' hL' hR' hLp hRp T' hTransfer f B hB).2

end NHBandPoisson
