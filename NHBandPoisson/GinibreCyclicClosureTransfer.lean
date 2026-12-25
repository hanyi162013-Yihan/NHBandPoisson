module

public import NHBandPoisson.GinibreAngularFractionalClosure
public import NHBandPoisson.GinibreBridgeConvolution

/-! In the finite-product conventions used by the heat bridge,
the fractional angular transfer preserves every central closure test. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

theorem ginibreOrderedFinProduct_cyclicGauge {G : Type*} [Group G]
    {n : ℕ} (x c : Fin (n+1) → G) :
    ginibreOrderedFinProduct (fun i ↦ c ((finRotate (n+1)).symm i)*x i*(c i)⁻¹) =
      c (Fin.last n)*ginibreOrderedFinProduct x*(c (Fin.last n))⁻¹ := by
  let f (j : ℕ) : Fin (n+1) := ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩
  let ω (j : ℕ) := c ((finRotate (n+1)).symm (f j))
  let g (j : ℕ) := x (f j)
  have hf (i : Fin (n+1)) : f i.val=i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have hSucc (i : Fin (n+1)) : f (i.val+1)=finRotate (n+1) i := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add]
    by_cases h : n=0
    · subst n; simp
    · have hL : 1<n+1 := by omega
      change (i.val+1)%(n+1)=(i.val+(1:Fin (n+1)).val)%(n+1)
      rw [Fin.val_one', Nat.mod_eq_of_lt hL]
  have hω (i : Fin (n+1)) : ω (i.val+1)=c i := by
    unfold ω
    rw [hSucc,(finRotate (n+1)).symm_apply_apply]
  have h0 : ω 0=c (Fin.last n) := by
    unfold ω
    have h : f 0=(0:Fin (n+1)) := by apply Fin.ext; simp [f]
    rw [h,← finRotate_last (n:=n),(finRotate (n+1)).symm_apply_apply]
  have hLast : ω (n+1)=ω 0 := by
    unfold ω
    congr 2
    apply Fin.ext
    simp [f]
  have hEq : (fun i ↦ c ((finRotate (n+1)).symm i)*x i*(c i)⁻¹) =
      fun i : Fin (n+1) ↦ ω i.val*g i.val*(ω (i.val+1))⁻¹ := by
    funext i
    rw [hω]
    simp only [g,ω,hf]
  have hX : x=(fun i : Fin (n+1) ↦ g i.val) := by
    funext i
    simp only [g,hf]
  rw [hEq,hX]
  change ginibreOrderedProduct (fun j ↦ ω j*g j*(ω (j+1))⁻¹) (n+1) =
    c (Fin.last n)*ginibreOrderedProduct g (n+1)*(c (Fin.last n))⁻¹
  have h := ginibreOrderedProduct_conjugate_edges g (fun j ↦ (ω j)⁻¹) (n+1)
  simpa only [inv_inv,hLast,h0] using h

variable {k n : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreOrderedFinProduct_angularFractionalTransfer (ξ : Fin (n+1) → M)
    (hξ : ∀ i, (ξ i).IsHermitian) (β₀ β₁ : ℝ) (hβ : β₀+β₁=1) :
    let a (i : Fin (n+1)) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
    let b (i : Fin (n+1)) := ginibreAngularFractionalStep β₁ (ξ i) (hξ i)
    ginibreOrderedFinProduct (fun i ↦ a ((finRotate (n+1)).symm i)*b i) =
      a (Fin.last n)*ginibreOrderedFinProduct (fun i ↦ ginibreHermitianExponential (ξ i) (hξ i))*
        (a (Fin.last n))⁻¹ := by
  intro a b
  let x (i : Fin (n+1)) := ginibreHermitianExponential (ξ i) (hξ i)
  have hX (i : Fin (n+1)) : x i=b i*a i := by
    unfold x a b
    rw [← ginibreAngularFractionalStep_add,add_comm β₁ β₀,hβ,ginibreAngularFractionalStep_one]
  have hEq (i : Fin (n+1)) : a ((finRotate (n+1)).symm i)*b i =
      a ((finRotate (n+1)).symm i)*x i*(a i)⁻¹ := by
    rw [hX,mul_assoc,mul_inv_cancel_right]
  simp_rw [hEq]
  exact ginibreOrderedFinProduct_cyclicGauge x a

theorem ginibreOrderedFinProduct_angularTransfer_central {V : Type*} (φ : U → V)
    (hφ : ∀ g t, φ (g*t*g⁻¹)=φ t) (ξ : Fin (n+1) → M)
    (hξ : ∀ i, (ξ i).IsHermitian) (β₀ β₁ : ℝ) (hβ : β₀+β₁=1) :
    let a (i : Fin (n+1)) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
    let b (i : Fin (n+1)) := ginibreAngularFractionalStep β₁ (ξ i) (hξ i)
    φ (ginibreOrderedFinProduct (fun i ↦ a ((finRotate (n+1)).symm i)*b i)) =
      φ (ginibreOrderedFinProduct (fun i ↦ ginibreHermitianExponential (ξ i) (hξ i))) := by
  intro a b
  have h := ginibreOrderedFinProduct_angularFractionalTransfer ξ hξ β₀ β₁ hβ
  change ginibreOrderedFinProduct (fun i ↦ a ((finRotate (n+1)).symm i)*b i)=_ at h
  rw [h,hφ]

end NHBandPoisson
