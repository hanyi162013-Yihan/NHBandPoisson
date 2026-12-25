module

public import NHBandPoisson.CrossoverPhysicalCausalGauge

/-! The site and edge zero modes become the same coefficient after
the physical frame change and a scalar balance of the two rows. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => Matrix P P ℂ
local notation "U" => ComplexUnitary F

theorem crossoverPhysicalCausal_balanced_blocks (H₀ H₁ : M) (y₀ y₁ : U) (Z : A)
    (hH₀ : IsUnit H₀.det) {L W r : ℝ} (hL : 0<L) (hW : 0<W) (hr : 0<r) :
    let σ := ((Real.sqrt (L*W))⁻¹:ℝ)
    let s := Real.sqrt ((3/2)*r)
    let c := Real.sqrt (crossoverBrownianTime ((L/W)/r))
    let P₀ := crossoverPhysicalCausalTopFrame H₀
    let P₁ := crossoverPhysicalCausalTopFrame H₁
    let Q₀ := crossoverPhysicalCausalBottomFrame H₀ y₀
    let Q₁ := crossoverPhysicalCausalBottomFrame H₁ y₁
    let S := (H₁*H₁ᴴ)
    ((σ*r⁻¹*s:ℝ):ℂ) • (P₀⁻¹*(P₀*Z*P₁⁻¹)*Q₁)=
      ((c/L:ℝ):ℂ) • (Z*crossoverInverseTensor S y₁) ∧
    ((σ*((3/2)/s):ℝ):ℂ) •
        (Q₀⁻¹*((1:M) ⊗ₖ y₀.val*(-(P₁*Z*P₀⁻¹)ᴴ)*((1:M) ⊗ₖ y₁.valᴴ))*P₁)=
      -(((c/L:ℝ):ℂ) • (Zᴴ*crossoverPositiveTensor S y₁)) := by
  intro σ s c P₀ P₁ Q₀ Q₁ S
  obtain ⟨hSite,hEdge⟩ := crossoverPhysicalCausal_scalar_balance hL hW hr
  change L*σ*(r⁻¹*s)=c at hSite
  change L*σ*((3/2)/s)=c at hEdge
  have h₀ : σ*r⁻¹*s=c/L := (eq_div_iff hL.ne').mpr (by
    calc
      _ = L*σ*(r⁻¹*s) := by ring
      _ = _ := hSite)
  have h₁ : σ*((3/2)/s)=c/L := (eq_div_iff hL.ne').mpr (by
    calc
      _ = L*σ*((3/2)/s) := by ring
      _ = _ := hEdge)
  constructor
  · rw [h₀,show P₀⁻¹*(P₀*Z*P₁⁻¹)*Q₁=Z*crossoverInverseTensor S y₁ from
      crossoverPhysicalCausalGauge_top H₀ H₁ y₁ Z hH₀]
  · rw [h₁,show Q₀⁻¹*((1:M) ⊗ₖ y₀.val*(-(P₁*Z*P₀⁻¹)ᴴ)*((1:M) ⊗ₖ y₁.valᴴ))*P₁=
      -(Zᴴ*crossoverPositiveTensor S y₁) from crossoverPhysicalCausalGauge_bottom H₀ H₁ y₀ y₁ Z hH₀,
      smul_neg]

end NHBandPoisson
