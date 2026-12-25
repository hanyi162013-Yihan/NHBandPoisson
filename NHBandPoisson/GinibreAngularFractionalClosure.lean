module

public import NHBandPoisson.GinibreCyclicAngularTransfer
public import NHBandPoisson.GinibreIncrementLogChart

/-! Fractional unitary steps preserve the cyclic constraint and its central regularizations. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def ginibreAngularFractionalStep (t : ℝ) (X : M) (hX : X.IsHermitian) : U :=
  ginibreHermitianExponential (t • X) (hX.smul (IsSelfAdjoint.all t))

theorem ginibreAngularFractionalStep_add (a b : ℝ) (X : M) (hX : X.IsHermitian) :
    ginibreAngularFractionalStep (a+b) X hX =
      ginibreAngularFractionalStep a X hX*ginibreAngularFractionalStep b X hX :=
  ginibreHermitianExponential_real_smul_add X a b _ _ _

theorem ginibreAngularFractionalStep_one (X : M) (hX : X.IsHermitian) :
    ginibreAngularFractionalStep 1 X hX = ginibreHermitianExponential X hX := by
  apply Subtype.ext
  change ginibreMatrixExponential (Complex.I • ((1:ℝ) • X)) =
    ginibreMatrixExponential (Complex.I • X)
  rw [one_smul]

theorem ginibreOrderedProduct_angularFractionalTransfer (ξ : ℕ → M)
    (hξ : ∀ i, (ξ i).IsHermitian) (n : ℕ) (hCycle : ξ n=ξ 0) (β₀ β₁ : ℝ) (hβ : β₀+β₁=1) :
    let a (i : ℕ) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
    let b (i : ℕ) := ginibreAngularFractionalStep β₁ (ξ (i+1)) (hξ (i+1))
    ginibreOrderedProduct (fun i ↦ a i*b i) n =
      a 0*ginibreOrderedProduct (fun i ↦ ginibreHermitianExponential (ξ (i+1)) (hξ (i+1))) n*(a 0)⁻¹ := by
  let a (i : ℕ) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
  let b (i : ℕ) := ginibreAngularFractionalStep β₁ (ξ (i+1)) (hξ (i+1))
  have hComm (i : ℕ) : Commute (a (i+1)) (b i) := by
    change a (i+1)*b i = b i*a (i+1)
    dsimp only [a,b]
    rw [← ginibreAngularFractionalStep_add,← ginibreAngularFractionalStep_add,add_comm β₀ β₁]
  have hClose : a n=a 0 := by
    apply Subtype.ext
    change ginibreMatrixExponential (Complex.I • (β₀ • ξ n)) =
      ginibreMatrixExponential (Complex.I • (β₀ • ξ 0))
    rw [hCycle]
  have hLocal (i : ℕ) : a (i+1)*b i = ginibreHermitianExponential (ξ (i+1)) (hξ (i+1)) := by
    dsimp only [a,b]
    rw [← ginibreAngularFractionalStep_add,hβ,ginibreAngularFractionalStep_one]
  dsimp only
  change ginibreOrderedProduct (fun i ↦ a i*b i) n = _
  rw [ginibreOrderedProduct_transfer a b n hComm,hClose]
  exact congrArg (fun p : U ↦ a 0*p*(a 0)⁻¹)
    (congrArg (fun g : ℕ → U ↦ ginibreOrderedProduct g n) (funext hLocal))

theorem ginibreOrderedProduct_angularTransfer_central {A : Type*} (φ : U → A)
    (hφ : ∀ g t, φ (g*t*g⁻¹)=φ t) (ξ : ℕ → M)
    (hξ : ∀ i, (ξ i).IsHermitian) (n : ℕ) (hCycle : ξ n=ξ 0) (β₀ β₁ : ℝ) (hβ : β₀+β₁=1) :
    let a (i : ℕ) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
    let b (i : ℕ) := ginibreAngularFractionalStep β₁ (ξ (i+1)) (hξ (i+1))
    φ (ginibreOrderedProduct (fun i ↦ a i*b i) n) =
      φ (ginibreOrderedProduct (fun i ↦ ginibreHermitianExponential (ξ (i+1)) (hξ (i+1))) n) := by
  dsimp only
  rw [ginibreOrderedProduct_angularFractionalTransfer ξ hξ n hCycle β₀ β₁ hβ]
  exact hφ _ _

theorem exists_ginibreHermitianExp_logProduct_eq (k₀ : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ X Y : Matrix (Fin k₀) (Fin k₀) ℂ, ∀ (hX : X.IsHermitian) (hY : Y.IsHermitian),
      ‖X‖<δ → ‖Y‖<δ →
      ∃ h : (ginibreHermitianLogProduct X Y).IsHermitian,
        ginibreHermitianExponential (ginibreHermitianLogProduct X Y) h =
          ginibreHermitianExponential X hX*ginibreHermitianExponential Y hY := by
  obtain ⟨δ,hδ,hExp,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k₀)
  refine ⟨δ,hδ,fun X Y hX hY hx hy ↦ ⟨hHerm X Y hX hY hx hy,?_⟩⟩
  exact Subtype.ext (hExp X Y hx hy)

end NHBandPoisson
