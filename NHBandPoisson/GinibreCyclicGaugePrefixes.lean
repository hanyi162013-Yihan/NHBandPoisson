module

public import NHBandPoisson.GinibreCyclicClosureTransfer

/-! Along an open arc of the cycle, the nonlinear angular transfer
changes the ordered product by its two endpoint factors. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

def ginibreCyclicGaugeEndpoint {G : Type*} {n : ℕ} (c : Fin (n+1) → G) (j : ℕ) : G :=
  c ((finRotate (n+1)).symm ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩)

set_option maxHeartbeats 2200000 in
theorem ginibreOrderedFinProduct_prefix_cyclicGauge {G : Type*} [Group G] {n m : ℕ}
    (hm : m≤n+1) (x c : Fin (n+1) → G) :
    ginibreOrderedFinProduct (fun i : Fin m ↦
      c ((finRotate (n+1)).symm (Fin.castLE hm i))*x (Fin.castLE hm i)*(c (Fin.castLE hm i))⁻¹) =
      ginibreCyclicGaugeEndpoint c 0*ginibreOrderedFinProduct (fun i : Fin m ↦ x (Fin.castLE hm i))*
        (ginibreCyclicGaugeEndpoint c m)⁻¹ := by
  let f (j : ℕ) : Fin (n+1) := ⟨j%(n+1),Nat.mod_lt _ (by omega)⟩
  let ω := ginibreCyclicGaugeEndpoint c
  let g (j : ℕ) := x (f j)
  have hf (i : Fin (n+1)) : f i.val=i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hSucc (i : Fin (n+1)) : f (i.val+1)=finRotate (n+1) i := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add]
    by_cases h : n=0
    · subst n
      simp
    · have hL : 1<n+1 := by omega
      change (i.val+1)%(n+1)=(i.val+(1:Fin (n+1)).val)%(n+1)
      rw [Fin.val_one',Nat.mod_eq_of_lt hL]
  have hω (i : Fin (n+1)) : ω (i.val+1)=c i := by
    change c ((finRotate (n+1)).symm (f (i.val+1)))=c i
    rw [hSucc,(finRotate (n+1)).symm_apply_apply]
  have hf' (i : Fin m) : f i.val=Fin.castLE hm i := hf (Fin.castLE hm i)
  have hg (i : Fin m) : g i.val=x (Fin.castLE hm i) := congrArg x (hf' i)
  have hEq : (fun i : Fin m ↦ c ((finRotate (n+1)).symm (Fin.castLE hm i))*x (Fin.castLE hm i)*
        (c (Fin.castLE hm i))⁻¹) =
      fun i : Fin m ↦ ω i.val*g i.val*(ω (i.val+1))⁻¹ := by
    funext i
    rw [← hω (Fin.castLE hm i),← hg i]
    have he : ω i.val=c ((finRotate (n+1)).symm (Fin.castLE hm i)) :=
      congrArg (fun j ↦ c ((finRotate (n+1)).symm j)) (hf' i)
    rw [he]
    rfl
  have hX : (fun i : Fin m ↦ x (Fin.castLE hm i))=(fun i : Fin m ↦ g i.val) :=
    (funext hg).symm
  rw [hEq,hX]
  change ginibreOrderedProduct (fun j ↦ ω j*g j*(ω (j+1))⁻¹) m =
    ω 0*ginibreOrderedProduct g m*(ω m)⁻¹
  simpa only [inv_inv] using
    (ginibreOrderedProduct_conjugate_edges g (fun j ↦ (ω j)⁻¹) m)

local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ

theorem ginibreOrderedFinProduct_prefix_angularFractionalTransfer {k n m : ℕ} (hm : m≤n+1)
    (ξ : Fin (n+1) → M[k]) (hξ : ∀ i, (ξ i).IsHermitian) (β₀ β₁ : ℝ) (hβ : β₀+β₁=1) :
    let a (i : Fin (n+1)) := ginibreAngularFractionalStep β₀ (ξ i) (hξ i)
    let b (i : Fin (n+1)) := ginibreAngularFractionalStep β₁ (ξ i) (hξ i)
    let x (i : Fin (n+1)) := ginibreHermitianExponential (ξ i) (hξ i)
    ginibreOrderedFinProduct (fun i : Fin m ↦ a ((finRotate (n+1)).symm (Fin.castLE hm i))*b (Fin.castLE hm i)) =
      ginibreCyclicGaugeEndpoint a 0*ginibreOrderedFinProduct (fun i : Fin m ↦ x (Fin.castLE hm i))*
        (ginibreCyclicGaugeEndpoint a m)⁻¹ := by
  intro a b x
  have hX (i : Fin (n+1)) : x i=b i*a i := by
    unfold x a b
    rw [← ginibreAngularFractionalStep_add,add_comm β₁ β₀,hβ,ginibreAngularFractionalStep_one]
  have hEq (i : Fin (n+1)) : a ((finRotate (n+1)).symm i)*b i =
      a ((finRotate (n+1)).symm i)*x i*(a i)⁻¹ := by
    rw [hX,mul_assoc,mul_inv_cancel_right]
  simp_rw [hEq]
  exact ginibreOrderedFinProduct_prefix_cyclicGauge hm x a

end NHBandPoisson
