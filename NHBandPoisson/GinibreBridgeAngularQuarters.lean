module

public import NHBandPoisson.GinibreBridgeAngularCubicWindow
public import NHBandPoisson.GinibreAngularQuarterWindows

/-! Four short bridge windows give the variance bound for the whole
truncated angular sum. The peak and log hypotheses are those of the
one-step heat law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 3000000 in
theorem memLp_and_integral_sq_ginibreBridgeAngularTruncated_le
    (k L : ℕ) [NeZero L] (hL : 8 ≤ L)
    (p : ℝ → G[k] → ℝ≥0∞) (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C)
    (hUpper : ∀ j : ℕ, 0 < j → j ≤ L → (p ((j:ℝ)*τ) 1).toReal ≤ C/(((j:ℝ)*τ)^q))
    (hLower : c/(((L:ℝ)*τ)^q) ≤ (p ((L:ℝ)*τ) 1).toReal)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ)
    (hProb : IsProbabilityMeasure ((complexUnitaryHaar (Fin k)).withDensity (p τ)))
    {v a r : ℝ} (hv : 0≤v) (ha : |a|≤r) (hhalf : 1/2≤r) (hr : r<1) :
    let η := (complexUnitaryHaar (Fin k)).withDensity (p τ)
    let ρ := η.map ζ
    MeasurePreserving (fun z : M[k] ↦ -z) ρ ρ →
    MemLp id 6 ρ → eLpNorm id 6 ρ≤ENNReal.ofReal v →
    ∀ hCast : (L-1)+1=L,
    let ν := ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (L-1)
    let F (x : Fin ((L-1)+1) → G[k]) :=
      ∑ i : Fin L, ginibreCyclicAngularCubic a (L/4) (ζ ∘ x ∘ Fin.cast hCast.symm) i
    MemLp F 2 ν ∧ (∫ x, (F x)^2 ∂ν) ≤
      16*((C/c)*3^q)*((L:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹)) := by
  intro η ρ hNeg hMom hNorm hCast ν F
  let N := L/4
  let D := (C/c)*3^q
  let B := (384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹)
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hWin (m : ℕ) (hShort : 3*m ≤ 2*L) (hFit : m ≤ L)
      (s : Fin L) (S : Finset (Fin m)) (hS : ∀ i∈S, N ≤ i.val) :
      let e := ginibreCyclicWindowIndex hFit s
      let T (x : Fin ((L-1)+1) → G[k]) :=
        ∑ i ∈ S, ginibreCyclicAngularCubic a N (ζ ∘ x ∘ Fin.cast hCast.symm) (e i)
      MemLp T 2 ν ∧ (∫ x, (T x)^2 ∂ν) ≤ D*(m:ℝ)*B := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ L by omega)
    have hL' : L=m+n+1 := by omega
    clear hn
    subst L
    have hW : ((m+n:ℕ)+1:ℝ) ≤ 3*(n+1:ℝ) := by
      exact_mod_cast (show (m+n)+1 ≤ 3*(n+1) by omega)
    have hU := hUpper (n+1) (by omega) (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at hU
    rw [show ((m+n+1:ℕ):ℝ) = ((m+n:ℕ):ℝ)+1 from Nat.cast_succ _] at hLower
    have h := memLp_and_integral_sq_ginibreBridgeAngularWindow_le k p hMeas hSG hSym hFinite
      hτ hq hc hC m n hW hU hLower ζ hζ hProb hv ha hhalf hr N s S hS hNeg hMom hNorm
    intro e T
    have hEq : T = fun x ↦ ∑ i ∈ S, ginibreCyclicAngularCubic a N (ζ ∘ x) (e i) := by
      funext x
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hEq]
    exact ⟨h.1,h.2.trans_eq (by unfold D B; ring)⟩
  let m (s : Fin 4) := N+ginibreAngularQuarterLength L s
  have hShort (s : Fin 4) : 3*m s ≤ 2*L := ginibreAngularQuarterWindow_le L s hL
  have hFit (s : Fin 4) : m s ≤ L := by have := hShort s; omega
  let T (s : Fin 4) (x : Fin ((L-1)+1) → G[k]) :=
    ∑ i ∈ ginibreAngularQuarterReadouts L s,
      ginibreCyclicAngularCubic a N (ζ ∘ x ∘ Fin.cast hCast.symm)
        (ginibreCyclicWindowIndex (hFit s) (ginibreAngularQuarterWindowStart s) i)
  have hT (s : Fin 4) : MemLp (T s) 2 ν ∧ (∫ x, (T s x)^2 ∂ν) ≤ D*(m s:ℝ)*B :=
    hWin (m s) (hShort s) (hFit s) (ginibreAngularQuarterWindowStart s)
      (ginibreAngularQuarterReadouts L s) (fun _ ↦ ginibreAngularQuarterReadouts_ge)
  have hEq : F = fun x ↦ ∑ s : Fin 4, T s x := by
    funext x
    exact sum_eq_ginibreAngularQuarterWindowSums _ hFit
  rw [hEq]
  refine ⟨memLp_finsetSum _ (fun s _ ↦ (hT s).1),?_⟩
  calc
    _ ≤ ((Finset.univ : Finset (Fin 4)).card:ℝ)*∑ s : Fin 4, ∫ x, (T s x)^2 ∂ν :=
      integral_finsetSum_sq_le _ (fun s _ ↦ (hT s).1)
    _ ≤ (4:ℝ)*∑ _ : Fin 4, D*(L:ℝ)*B := by
      simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun s _ ↦ (hT s).2.trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hFit s) hD) hB
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; unfold D B; ring

end NHBandPoisson
