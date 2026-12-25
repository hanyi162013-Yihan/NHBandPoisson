module

public import NHBandPoisson.GrowingDensityPinnedWindowWeight

/-! The refilled table supplies a lower bound for the actual fixed-sign
normalizer conditional on the exterior. Only the window factors enter. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

theorem growingDensityPinnedWindowWitness_cell_lower
    (hW : 0<W) (r : Fin (n+1)) (q : ℝ) (hq : 0≤q) (hq' : q<1)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (η : ℕ) (ha : 2*((W-kernelBalancedLevel W q)/3+η)+1≤W-kernelBalancedLevel W q)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e →
      x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η)
    (i j : Fin (n+1)) (hi : i∈R) (hAdj : OpenAdjacent i j) :
    (W-kernelBalancedLevel W q)/3-(2*η+1)≤(growingDensityPinnedWindowWitness W r q R x).2 i j := by
  let a := W-kernelBalancedLevel W q
  let b := a/3
  let u := growingDensityPinnedWindowWitness W r q R x
  let A := growingDensityPinnedTableCapacity W r u.1
  have hValues (j : Fin (n+1)) (hj : i.val+1=j.val ∨ j.val+1=i.val) :
      u.2 i j≤b+η ∧ b≤u.2 i j+η := by
    obtain ⟨e,he,h⟩ := growingDensityPinnedWindowWitness_offDiag W r q R x i j hj
    change u.2 i j=ite (growingDensityPinnedWindowEdge R e) b (x.2 e.castSucc e.succ) at h
    by_cases he' : growingDensityPinnedWindowEdge R e
    · simp [h,he']
    · have hR : e.castSucc∈R ∨ e.succ∈R := he.elim (fun hh ↦ Or.inl (hh ▸ hi)) (fun hh ↦ Or.inr (hh ▸ hi))
      rw [h,ite_eq_right he']
      exact hCut e ⟨hR,he'⟩
  change b-(2*η+1)≤u.2 i j
  rcases hAdj with h|h
  · subst j
    have hu := growingDensityPinnedWindowWitness_feasible hW r q hq hq' R x hx η ha
      (fun e he ↦ (hCut e he).1)
    obtain ⟨hRows,_,hS⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hu).2
    rw [growingDensityTable_diagonal_eq_sub_flux A u.2 hRows hS]
    have hSum : (∑ j∈kernelPathNeighbors i,u.2 i j)≤2*(b+η) := by
      calc
        _ ≤ ∑ _j∈kernelPathNeighbors i,(b+η) := Finset.sum_le_sum fun j hj ↦
          (hValues j (show i.val+1=j.val ∨ j.val+1=i.val from by
            simpa [kernelPathNeighbors,or_comm] using hj)).1
        _ = (kernelPathNeighbors i).card*(b+η) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_kernelPathNeighbors_le_two i)
    have hA : a-1≤A i := by
      unfold A growingDensityPinnedTableCapacity
      simp only [u,growingDensityPinnedWindowWitness,ite_eq_left hi]
      unfold a
      split_ifs <;> omega
    have hb : 3*b≤a := by dsimp only [b]; omega
    omega
  · have := (hValues j h).2
    omega

def growingDensityPinnedWindowFactorBase (W : ℕ) (q : ℝ) (η : ℕ) : ℝ :=
  (((W-kernelBalancedLevel W q)/3-(2*η+1):ℕ):ℝ)/(W:ℝ)

private theorem growingDensityPinnedWindowFactorBase_pos (hW : 0<W) (q : ℝ) (η : ℕ)
    (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3) :
    0<growingDensityPinnedWindowFactorBase W q η := by
  unfold growingDensityPinnedWindowFactorBase
  exact div_pos (by exact_mod_cast (show 0<(W-kernelBalancedLevel W q)/3-(2*η+1) by omega))
    (Nat.cast_pos.mpr hW)

theorem growingDensityPinnedWindowWitness_factor_lower (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q<1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (η : ℕ) (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e →
      x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η) :
    (growingDensityPinnedWindowFactorBase W q η)^((growingDensityPinnedWindowMarkedEdges κ R).card+1) *
      (Real.exp (-3*D)/3)^R.card ≤
      growingDensityPinnedWindowFactor W r transverse κ q y R (growingDensityPinnedWindowWitness W r q R x) := by
  let a := W-kernelBalancedLevel W q
  let b := a/3
  let m := b-(2*η+1)
  let c := growingDensityPinnedWindowFactorBase W q η
  let u := growingDensityPinnedWindowWitness W r q R x
  let A := growingDensityPinnedTableCapacity W r u.1
  have hW₀ : 0<W := by omega
  have hW' : (0:ℝ)<W := by exact_mod_cast hW₀
  have hb : 2*η+2≤b := hLarge
  have ha : 2*(b+η)+1≤a := by have : 3*b≤a := by dsimp only [b]; omega
                              omega
  have hc : 0≤c := (growingDensityPinnedWindowFactorBase_pos hW₀ q η hLarge).le
  have hc₁ : c≤1 := (div_le_one hW').mpr (by
    exact_mod_cast (show m≤W from (Nat.sub_le _ _).trans ((Nat.div_le_self a 3).trans (Nat.sub_le _ _))))
  have hMark (e : Fin n) (he : e∈growingDensityPinnedWindowMarkedEdges κ R) :
      c≤growingDensityPinnedFixedSignMarkFactor W r κ u e := by
    have hAdj : OpenAdjacent (κ.val e) (growingDensityPinnedColumnOwner r e) := by
      rcases κ.property e with h|h <;> rcases growingDensityPinnedColumnOwner_incident r e with h'|h'
      · rw [h,h']; exact Or.inl rfl
      · rw [h,h']; exact Or.inr (Or.inl rfl)
      · rw [h,h']; exact Or.inr (Or.inr rfl)
      · rw [h,h']; exact Or.inl rfl
    have hi : κ.val e∈R := (Finset.mem_filter.mp he).2
    apply div_le_div_of_nonneg_right _ hW'.le
    exact_mod_cast growingDensityPinnedWindowWitness_cell_lower hW₀ r q hq hq' R x hx η ha hCut
      (κ.val e) (growingDensityPinnedColumnOwner r e) hi hAdj
  have hB : c≤(if r∈R then growingDensityPinnedReferenceBranchFactor W r transverse A else 1) := by
    split_ifs with hr
    · unfold growingDensityPinnedReferenceBranchFactor
      split
      · have hA : A r=a-1 := by
          unfold A growingDensityPinnedTableCapacity
          simp only [u,growingDensityPinnedWindowWitness,ite_eq_left hr,ite_true]
          unfold a
          omega
        have hM : m≤A r := by rw [hA]; have := Nat.div_le_self a 3; omega
        exact div_le_div₀ (by positivity : (0:ℝ)≤A r) (by exact_mod_cast hM)
          (by exact_mod_cast (show 0<W-1 by omega)) (by exact_mod_cast Nat.sub_le W 1)
      · exact hc₁
    · exact hc₁
  have hR (i : Fin (n+1)) := (growingDensityPinnedFixedSignRowFactor_bounds
    W r transverse A q D hq hq'.le hD y hy κ i).1
  have hm : c^(growingDensityPinnedWindowMarkedEdges κ R).card ≤
      ∏ e∈growingDensityPinnedWindowMarkedEdges κ R,growingDensityPinnedFixedSignMarkFactor W r κ u e := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hc) hMark
  have hRows : (Real.exp (-3*D)/3)^R.card≤∏ i∈R,growingDensityPinnedFixedSignRowFactor W r transverse A q y κ i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hR i)
  unfold growingDensityPinnedWindowFactor
  dsimp only
  rw [pow_succ' c]
  exact mul_le_mul (mul_le_mul hB hm (pow_nonneg hc _) (hc.trans hB)) hRows
    (by positivity) (mul_nonneg (hc.trans hB) ((pow_nonneg hc _).trans hm))

theorem growingDensityPinnedWindowFactor_bounds (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) :
    0≤growingDensityPinnedWindowFactor W r transverse κ q y R x ∧
      growingDensityPinnedWindowFactor W r transverse κ q y R x≤
        (Real.exp (2*D)*(1+3*(W:ℝ)))^R.card := by
  let A := growingDensityPinnedTableCapacity W r x.1
  let B := if r∈R then growingDensityPinnedReferenceBranchFactor W r transverse A else 1
  let U := Real.exp (2*D)*(1+3*(W:ℝ))
  let S := growingDensityPinnedWindowMarkedEdges κ R
  let M := growingDensityPinnedFixedSignMarkFactor W r κ x
  let F := growingDensityPinnedFixedSignRowFactor W r transverse A q y κ
  have hB : 0≤B ∧ B≤1 := by
    unfold B growingDensityPinnedReferenceBranchFactor
    split_ifs <;> try exact ⟨zero_le_one,le_rfl⟩
    exact ⟨by positivity,(div_le_one (by exact_mod_cast (show 0<W-1 by omega))).mpr
      (by exact_mod_cast (show A r≤W-1 by simp [A,growingDensityPinnedTableCapacity]))⟩
  have hM (e : Fin n) : 0≤M e := by unfold M growingDensityPinnedFixedSignMarkFactor; positivity
  have hM₁ : (∏ e∈S,M e)≤1 := by
    refine (Finset.prod_le_prod₀ (fun e _ ↦ hM e) (fun e _ ↦
      growingDensityPinnedFixedSignMarkFactor_le_one (by omega) r κ x hx e)).trans_eq ?_
    simp
  have hF (i : Fin (n+1)) : 0≤F i ∧ F i≤U := by
    obtain ⟨h₀,h₁⟩ := growingDensityPinnedFixedSignRowFactor_bounds W r transverse A q D hq hq' hD y hy κ i
    exact ⟨(by positivity : 0≤Real.exp (-3*D)/3).trans h₀,h₁⟩
  change 0≤B*(∏ e∈S,M e)*(∏ i∈R,F i) ∧ B*(∏ e∈S,M e)*(∏ i∈R,F i)≤U^R.card
  have hP : 0≤∏ i∈R,F i := Finset.prod_nonneg fun i _ ↦ (hF i).1
  refine ⟨mul_nonneg (mul_nonneg hB.1 (Finset.prod_nonneg fun e _ ↦ hM e)) hP,?_⟩
  calc
    _ ≤ 1*(∏ i∈R,F i) := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hB.1 hM₁).trans hB.2) hP
    _ ≤ _ := by rw [one_mul,← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun i _ ↦ (hF i).1) (fun i _ ↦ (hF i).2)

def growingDensityPinnedWindowNormalizerLower (W : ℕ) (κ : OpenPathEdgeAssignment n)
    (q D : ℝ) (R : Finset (Fin (n+1))) (η : ℕ) : ℝ :=
  ((Real.exp (-11)/((W:ℝ)+1)^4)^R.card *
    Real.exp (-(9*(2*(η:ℝ)+3)^2/(((W-kernelBalancedLevel W q-1:ℕ):ℝ))) *
      ((growingDensityPinnedWindowBoundaryRows R).card:ℝ))) *
    ((growingDensityPinnedWindowFactorBase W q η)^((growingDensityPinnedWindowMarkedEdges κ R).card+1) *
      (Real.exp (-3*D)/3)^R.card)

theorem growingDensityPinnedWindowNormalizer_lower (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ) (hq : 0≤q) (hq' : q<1)
    (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (hInterior : ∀ i∈R, 0 < i.val ∧ i.val < n)
    (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (η : ℕ) (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e →
      x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η) :
    growingDensityPinnedWindowNormalizerLower W κ q D R η ≤
      ∑ z∈growingDensityPinnedExteriorFiber W r R x,growingDensityPinnedWindowWeight W r transverse κ q y R z := by
  let u := growingDensityPinnedWindowWitness W r q R x
  have hW₀ : 0<W := by omega
  have hFeas := growingDensityPinnedWindowWitness_feasible hW₀ r q hq hq' R x hx η
    (by omega) (fun e he ↦ (hCut e he).1)
  have hu : u∈growingDensityPinnedExteriorFiber W r R x :=
    (mem_growingDensityPinnedExteriorFiber W r R x u).mpr
      ⟨hFeas,growingDensityPinnedWindowWitness_exterior W r q R x hx⟩
  have hF (z : KernelFullTable n) (hz : z∈growingDensityPinnedExteriorFiber W r R x) :=
    growingDensityPinnedWindowFactor_bounds hW r transverse κ q D hq hq'.le hD y hy R z
      ((mem_growingDensityPinnedExteriorFiber W r R x z).mp hz).1
  have hRef (z : KernelFullTable n) : 0≤growingDensityPinnedWindowReferenceProduct W r q R z := by
    unfold growingDensityPinnedWindowReferenceProduct
    exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
      (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)
  calc
    _ ≤ growingDensityPinnedWindowWeight W r transverse κ q y R u := by
      unfold growingDensityPinnedWindowNormalizerLower growingDensityPinnedWindowWeight
      exact mul_le_mul (growingDensityPinnedWindowWitness_referenceProduct_lower hW₀ r q hq hq' R hInterior
        x hx η hLarge hCut) (growingDensityPinnedWindowWitness_factor_lower hW r transverse κ q D hq hq' hD
        y hy R x hx η hLarge hCut) (by unfold growingDensityPinnedWindowFactorBase; positivity) (hRef u)
    _ ≤ _ := Finset.single_le_sum (fun z hz ↦ mul_nonneg (hRef z) (hF z hz).1) hu

theorem growingDensityPinnedFixedSignTableProbability_conditioned_exterior_le (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q D : ℝ)
    (hq : 0≤q) (hq' : q<1) (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (hInterior : ∀ i∈R, 0 < i.val ∧ i.val < n)
    (x z : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r)
    (hz : z∈growingDensityPinnedExteriorFiber W r R x) (η : ℕ)
    (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hCut : ∀ e, growingDensityPinnedWindowCut R e →
      x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
      (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η)
    (hExt : growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x ≠ 0) :
    growingDensityPinnedFixedSignTableWeight W r transverse κ q y z /
      (∑ u∈growingDensityPinnedExteriorFiber W r R x,
        growingDensityPinnedFixedSignTableWeight W r transverse κ q y u) ≤
      ((Real.exp (2*D)*(1+3*(W:ℝ)))^R.card/growingDensityPinnedWindowNormalizerLower W κ q D R η) *
        growingDensityPinnedWindowReferenceProduct W r q R z := by
  have hL : 0<growingDensityPinnedWindowNormalizerLower W κ q D R η := by
    have hc := growingDensityPinnedWindowFactorBase_pos (W:=W) (by omega) q η hLarge
    unfold growingDensityPinnedWindowNormalizerLower
    positivity
  have hZ := growingDensityPinnedWindowNormalizer_lower hW r transverse κ q D hq hq' hD y hy
    R hInterior x hx η hLarge hCut
  have hU := growingDensityPinnedWindowFactor_bounds hW r transverse κ q D hq hq'.le hD y hy R z
    ((mem_growingDensityPinnedExteriorFiber W r R x z).mp hz).1
  have hRef : 0≤growingDensityPinnedWindowReferenceProduct W r q R z := by
    unfold growingDensityPinnedWindowReferenceProduct
    exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
      (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)
  rw [growingDensityPinnedFixedSignTableProbability_conditioned_exterior W r transverse κ q y R x z hz hExt]
  change (growingDensityPinnedWindowReferenceProduct W r q R z *
    growingDensityPinnedWindowFactor W r transverse κ q y R z) / _ ≤ _
  rw [mul_div_assoc, mul_comm _ (growingDensityPinnedWindowReferenceProduct W r q R z)]
  apply mul_le_mul_of_nonneg_left _ hRef
  exact div_le_div₀ (by positivity) hU.2 hL hZ

end NHBandPoisson
