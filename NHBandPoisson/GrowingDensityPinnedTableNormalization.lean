module

public import NHBandPoisson.GrowingDensityPinnedBalancedTable
public import NHBandPoisson.GrowingDensityPinnedTableFactors

/-! The two fixed-sign weights in the pinned joint law admit a uniform
global normalization bound and hence the independent-row buffer estimate. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

def growingDensityPinnedFixedSignTableWeight (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) : ℝ :=
  growingDensityPinnedTableReferenceWeight W r q x *
    growingDensityPinnedFixedSignTableFactor W r transverse κ q y x

def growingDensityPinnedFixedSignTableNormalizer (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ x ∈ growingDensityPinnedFeasibleTables W r,
    growingDensityPinnedFixedSignTableWeight W r transverse κ q y x

def growingDensityPinnedFixedSignTableProbability (W : ℕ) (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) : ℝ :=
  growingDensityPinnedFixedSignTableWeight W r transverse κ q y x /
    growingDensityPinnedFixedSignTableNormalizer W r transverse κ q y

def growingDensityPinnedFixedSignNormalizerLower (W n : ℕ) (δ D : ℝ) : ℝ :=
  ((Real.exp (-11)/((W:ℝ)+1)^4)*(δ/6*(Real.exp (-3*D)/3)))^(n+1)*(1/3:ℝ)^(W*2)

def growingDensityPinnedFixedSignComparisonExponent (W n : ℕ) (δ D : ℝ) : ℝ :=
  ((n+1:ℕ):ℝ)*(11+5*D+5*Real.log ((W:ℝ)+1)+Real.log (54/δ)) +
    ((W*2:ℕ):ℝ)*Real.log 3

private theorem growingDensityPinnedTableReferenceWeight_nonneg (r : Fin (n+1)) (q : ℝ)
    (hq : 0≤q) (x : KernelFullTable n) :
    0≤growingDensityPinnedTableReferenceWeight W r q x := by
  unfold growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
  apply Finset.prod_nonneg
  intro i _
  exact mul_nonneg (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)

private theorem growingDensityPinnedMarkedCell_adjacent (r : Fin (n+1))
    (κ : OpenPathEdgeAssignment n) (e : Fin n) :
    OpenAdjacent (κ.val e) (growingDensityPinnedColumnOwner r e) := by
  rcases κ.property e with ha|ha <;> rcases growingDensityPinnedColumnOwner_incident r e with hb|hb
  · rw [ha,hb]; exact Or.inl rfl
  · rw [ha,hb]; exact Or.inr (Or.inl rfl)
  · rw [ha,hb]; exact Or.inr (Or.inr rfl)
  · rw [ha,hb]; exact Or.inl rfl

theorem growingDensityPinnedBalancedWitness_factor_lower (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D : ℝ) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) (hlarge : 12≤δ*(W:ℝ)) (hD : 0≤D)
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) :
    (δ/6*(Real.exp (-3*D)/3))^(n+1) ≤ growingDensityPinnedFixedSignTableFactor W r transverse κ q y
      (growingDensityPinnedBalancedWitness W q r) := by
  let x := growingDensityPinnedBalancedWitness W q r
  have hW₀ : 0 < W := by omega
  refine growingDensityPinnedFixedSignTableFactor_lower W r transverse κ q D hq (by linarith) hD y hy x
    (by positivity) ?_ ?_
  · unfold growingDensityPinnedReferenceBranchFactor
    split
    · rw [growingDensityPinnedBalancedWitness_capacity W q r r]
      apply (le_div_iff₀ (by exact_mod_cast (show 0<W-1 by omega))).mpr
      have hA := kernelBalancedUnforced_ge hW₀ hq hδ hq'
      have ha : 1≤W-kernelBalancedLevel W q := by
        exact_mod_cast (show (1:ℝ)≤((W-kernelBalancedLevel W q:ℕ):ℝ) by linarith)
      simp only [growingDensityPinnedAllocationCapacity,ite_true,Nat.cast_sub ha,Nat.cast_one]
      calc
        _ ≤ δ*(W:ℝ)/6 := by
          have hw : ((W-1:ℕ):ℝ)≤W := by exact_mod_cast Nat.sub_le W 1
          linarith only [mul_le_mul_of_nonneg_left hw (show 0≤δ/6 by positivity)]
        _ ≤ _ := by linarith
    · linarith
  · intro e
    unfold growingDensityPinnedFixedSignMarkFactor
    apply (le_div_iff₀ (by exact_mod_cast hW₀)).mpr
    have h := growingDensityPinnedBalancedWitness_cell_scaled_lower hW₀ hq hδ hq'
      hlarge r (κ.val e) (growingDensityPinnedColumnOwner r e) (growingDensityPinnedMarkedCell_adjacent r κ e)
    linarith only [h]

theorem growingDensityPinnedFixedSignTableNormalizer_lower (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D : ℝ) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) (hlarge : 12≤δ*(W:ℝ)) (hD : 0≤D)
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) :
    growingDensityPinnedFixedSignNormalizerLower W n δ D ≤
      growingDensityPinnedFixedSignTableNormalizer W r transverse κ q y := by
  let x := growingDensityPinnedBalancedWitness W q r
  have hW₀ : 0 < W := by omega
  have hq₁ : q<1 := by linarith
  have hA := kernelBalancedUnforced_ge hW₀ hq hδ hq'
  have ha : 3≤W-kernelBalancedLevel W q := by
    exact_mod_cast (show (3:ℝ)≤((W-kernelBalancedLevel W q:ℕ):ℝ) by linarith)
  have hx := growingDensityPinnedBalancedWitness_feasible hW₀ q hq hq₁ r ha
  unfold growingDensityPinnedFixedSignTableNormalizer
  calc
    _ ≤ growingDensityPinnedFixedSignTableWeight W r transverse κ q y x := by
      unfold growingDensityPinnedFixedSignNormalizerLower growingDensityPinnedFixedSignTableWeight
      rw [mul_pow, mul_right_comm]
      exact mul_le_mul (growingDensityPinnedBalancedWitness_referenceWeight_lower hW₀ q hq hq₁ r ha)
        (growingDensityPinnedBalancedWitness_factor_lower hW r transverse κ q δ D hq hδ hq' hlarge hD y hy)
        (by positivity) (growingDensityPinnedTableReferenceWeight_nonneg r q hq x)
    _ ≤ _ := Finset.single_le_sum
      (fun b hb ↦ mul_nonneg (growingDensityPinnedTableReferenceWeight_nonneg r q hq b)
        (growingDensityPinnedFixedSignTableFactor_bounds hW r transverse κ q D hq hq₁.le hD y hy b hb).1) hx

private theorem growingDensityPinnedFixedSign_upper_le_comparison (W n : ℕ) (δ D : ℝ) (hδ : 0<δ) :
    (Real.exp (2*D)*(1+3*(W:ℝ)))^(n+1) ≤
      Real.exp (growingDensityPinnedFixedSignComparisonExponent W n δ D) *
        growingDensityPinnedFixedSignNormalizerLower W n δ D := by
  let w := (W:ℝ)+1
  let P := (Real.exp (-11)/w^4)*(δ/6*(Real.exp (-3*D)/3))
  let R := (54/δ)*Real.exp (11+5*D)*w^5
  have hw : 0<w := by unfold w; positivity
  have hExp5 : Real.exp (5*Real.log w)=w^5 := by
    rw [show (5:ℝ)=((5:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hw]
  have hExpR : Real.exp (11+5*D+5*Real.log w+Real.log (54/δ))=R := by
    rw [Real.exp_add,Real.exp_add (11+5*D),hExp5,Real.exp_log (by positivity)]
    unfold R
    ring
  have hExp : Real.exp (growingDensityPinnedFixedSignComparisonExponent W n δ D)=
      R^(n+1)*(3:ℝ)^(W*2) := by
    unfold growingDensityPinnedFixedSignComparisonExponent
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3),hExpR]
  have hRP : R*P=Real.exp (2*D)*(3*w) := by
    have hE : Real.exp (11+5*D)*Real.exp (-11)*Real.exp (-3*D)=Real.exp (2*D) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    unfold R P
    rw [← hE]
    field_simp [ne_of_gt hδ,ne_of_gt hw]
    ring
  have hInv : (3:ℝ)^(W*2)*(1/3:ℝ)^(W*2)=1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ (Real.exp (2*D)*(3*w))^(n+1) := by
      apply pow_le_pow_left₀ (by positivity) _ _
      exact mul_le_mul_of_nonneg_left (by unfold w; linarith) (Real.exp_nonneg _)
    _ = _ := by
      rw [← hRP,mul_pow,hExp]
      change R^(n+1)*P^(n+1)=(R^(n+1)*(3:ℝ)^(W*2))*(P^(n+1)*(1/3:ℝ)^(W*2))
      rw [mul_mul_mul_comm,hInv,mul_one]

theorem growingDensityPinnedFixedSignTableProbability_bounds (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D : ℝ) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) (hlarge : 12≤δ*(W:ℝ)) (hD : 0≤D)
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (x : KernelFullTable n)
    (hx : x∈growingDensityPinnedFeasibleTables W r) :
    0≤growingDensityPinnedFixedSignTableProbability W r transverse κ q y x ∧
    growingDensityPinnedFixedSignTableProbability W r transverse κ q y x ≤
      Real.exp (growingDensityPinnedFixedSignComparisonExponent W n δ D) *
        growingDensityPinnedTableReferenceWeight W r q x := by
  let Z := growingDensityPinnedFixedSignTableNormalizer W r transverse κ q y
  let C := growingDensityPinnedFixedSignComparisonExponent W n δ D
  let ref := growingDensityPinnedTableReferenceWeight W r q x
  let factor := growingDensityPinnedFixedSignTableFactor W r transverse κ q y x
  have hZ := growingDensityPinnedFixedSignTableNormalizer_lower hW r transverse κ q δ D hq hδ hq' hlarge hD y hy
  have hZ₀ : 0<Z := (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
    0<growingDensityPinnedFixedSignNormalizerLower W n δ D).trans_le hZ
  have hRef := growingDensityPinnedTableReferenceWeight_nonneg (W:=W) r q hq x
  have hF := growingDensityPinnedFixedSignTableFactor_bounds hW r transverse κ q D hq
    (by linarith) hD y hy x hx
  change 0≤ref*factor/Z ∧ ref*factor/Z≤Real.exp C*ref
  refine ⟨div_nonneg (mul_nonneg hRef hF.1) hZ₀.le,?_⟩
  rw [mul_div_assoc,mul_comm (Real.exp C) ref]
  apply mul_le_mul_of_nonneg_left _ hRef
  apply (div_le_iff₀ hZ₀).mpr
  exact hF.2.trans ((growingDensityPinnedFixedSign_upper_le_comparison W n δ D hδ).trans
    (mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)))

theorem growingDensityPinnedFixedSignTable_no_two_good_cuts_le (hW : 2≤W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D ε : ℝ) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) (hlarge : 12≤δ*(W:ℝ)) (hD : 0≤D)
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D) (E F : Finset (Fin n))
    (hE : ∀ e∈E, e.castSucc≠r) (hF : ∀ e∈F, e.castSucc≠r)
    (hε : 0≤ε) (hε' : ε≤2) :
    (∑ x ∈ growingDensityPinnedFeasibleTables W r,
      if ¬ ((∃ e∈E, ¬growingDensityTableRightCutBad W q ε x e) ∧
        (∃ f∈F, ¬growingDensityTableRightCutBad W q ε x f)) then
          growingDensityPinnedFixedSignTableProbability W r transverse κ q y x else 0) ≤
      Real.exp (growingDensityPinnedFixedSignComparisonExponent W n δ D) *
        ((8*Real.exp (-(W:ℝ)*ε^2/16))^E.card+(8*Real.exp (-(W:ℝ)*ε^2/16))^F.card) := by
  classical
  have h (x : KernelFullTable n) (hx : x∈growingDensityPinnedFeasibleTables W r) :=
    growingDensityPinnedFixedSignTableProbability_bounds hW r transverse κ q δ D hq hδ hq' hlarge hD y hy x hx
  exact growingDensityPinnedTable_no_two_good_cuts_le (by omega) r E F hE hF q ε
    (growingDensityPinnedFixedSignComparisonExponent W n δ D) hq (by linarith) hε hε'
    (growingDensityPinnedFixedSignTableProbability W r transverse κ q y)
    (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h x hx).2)

end NHBandPoisson
