module

public import NHBandPoisson.CrossoverRankOneFlatInverseFormula

/-! Fixed-lag limits of every entry of the flat augmented
inverse, and hence of the quadratic determinant lag coefficients. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology Fin.IntCast Fin.NatCast Fin.CommRing ComplexConjugate

namespace NHBandPoisson

def crossoverRankOneInfiniteFlatAugmentedInverse (a : ℂ) (s t : Bool) (k : ℤ) : ℂ :=
  let q := ‖a‖^2
  let r := ((1-q:ℝ):ℂ)
  let P := crossoverRankOneInfiniteFlatEdgeInverse q
  match s,t with
  | true,true => r⁻¹*(if k=0 then 1 else 0)-(q:ℂ)/r^2*((P k-P (k+1)-(P (k-1)-P k))/9)
  | true,false => -(a/r)*((P (k-1)-P k)/3)
  | false,true => (star a/r)*((P (k+1)-P k)/3)
  | false,false => P k

theorem eventually_fin_intCast_eq_zero_iff (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (k : ℤ) :
    ∀ᶠ n in atTop, (Int.cast k : Fin (l n+1))=0 ↔ k=0 := by
  filter_upwards [(tendsto_atTop.1 hl) (k.natAbs)] with n hn
  have hAbs : k.natAbs<l n+1 := by omega
  cases k with
  | ofNat k =>
    change Fin.ofNat (l n+1) k=0 ↔ (k:ℤ)=0
    rw [← Fin.val_eq_val,Fin.val_ofNat,Fin.val_zero,Nat.mod_eq_of_lt (show k<l n+1 from hAbs),Int.natCast_eq_zero]
  | negSucc k =>
    change -Fin.ofNat (l n+1) (k+1)=0 ↔ Int.negSucc k=0
    rw [neg_eq_zero,← Fin.val_eq_val,Fin.val_ofNat,Fin.val_zero,Nat.mod_eq_of_lt (show k+1<l n+1 from hAbs)]
    simp

set_option maxHeartbeats 1800000 in
theorem tendsto_crossoverRankOneFlatAugmentedInverse_int_lag
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (i : (n : ℕ) → Fin (l n+1)) (s t : Bool) (k : ℤ) :
    Tendsto (fun n ↦ (ginibreFlatAugmentedSiteEdge (l n+1) (a n))⁻¹
      (ginibreSiteEdgeLabel s (i n+(Int.cast k : Fin (l n+1)))) (ginibreSiteEdgeLabel t (i n)))
      atTop (𝓝 (crossoverRankOneInfiniteFlatAugmentedInverse a₀ s t k)) := by
  let q (n : ℕ) := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  let r (n : ℕ) := ((1-q n:ℝ):ℂ)
  let r₀ := ((1-q₀:ℝ):ℂ)
  let P (n : ℕ) := (ginibreFlatEdgeSchur (l n+1) (q n))⁻¹
  let P₀ := crossoverRankOneInfiniteFlatEdgeInverse q₀
  let j (n : ℕ) := i n+(Int.cast k : Fin (l n+1))
  have hq : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hR : Tendsto r atTop (𝓝 r₀) := Complex.continuous_ofReal.continuousAt.tendsto.comp (hq.const_sub 1)
  have hr₀ : r₀≠0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le hA).ne'
  have hQc : Tendsto (fun n ↦ (q n:ℂ)) atTop (𝓝 (q₀:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hq
  have h₀' : q₀≤1-δ := by dsimp [q₀]; linarith only [hA]
  have hQ : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ := hBulk.mono fun n hn ↦
    ⟨sq_nonneg _,by dsimp [q]; linarith only [hn]⟩
  have hP := tendsto_crossoverRankOneFlatEdgeSchur_inv_int_lag hδ hδ₁ (sq_nonneg _) h₀' q hq hQ l hl
  have hEntry : Tendsto (fun n ↦ P n (j n) (i n)) atTop (𝓝 (P₀ k)) := hP i k
  have hLeft : Tendsto (fun n ↦ P n (j n-1) (i n)) atTop (𝓝 (P₀ (k-1))) := by
    refine (hP i (k-1)).congr fun n ↦ ?_
    dsimp only [P,j]
    rw [Int.cast_sub,Int.cast_one,add_sub_assoc]
  have hRight : Tendsto (fun n ↦ P n (j n) (i n-1)) atTop (𝓝 (P₀ (k+1))) := by
    refine (hP (fun n ↦ i n-1) (k+1)).congr fun n ↦ ?_
    dsimp only [P,j]
    rw [Int.cast_add,Int.cast_one]
    congr 1
    abel
  have hBoth : Tendsto (fun n ↦ P n (j n-1) (i n-1)) atTop (𝓝 (P₀ k)) := by
    refine (hP (fun n ↦ i n-1) k).congr fun n ↦ ?_
    dsimp only [P,j]
    congr 1
    abel
  have hDiffL := (hLeft.sub hEntry).div_const (3:ℂ)
  have hDiffR := (hRight.sub hEntry).div_const (3:ℂ)
  have hDiffB := ((hBoth.sub hRight).sub (hLeft.sub hEntry)).div_const (9:ℂ)
  have hI : Tendsto (fun n ↦ (1:Matrix (Fin (l n+1)) (Fin (l n+1)) ℂ) (j n) (i n)) atTop
      (𝓝 (if k=0 then 1 else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_fin_intCast_eq_zero_iff l hl k] with n hn
    have hi : j n=i n ↔ k=0 := by
      refine Iff.trans ?_ hn
      constructor
      · intro he
        exact add_left_cancel (he.trans (add_zero _).symm)
      · intro he
        simp [j,he]
    simp [Matrix.one_apply,hi]
  have hA₀ : ∀ᶠ n in atTop, ‖a n‖^2<1 := hBulk.mono fun _ hn ↦ by linarith only [hδ,hn]
  have hF := (hR.inv₀ hr₀).mul hI
  have hRR := hQc.div (hR.pow 2) (pow_ne_zero 2 hr₀)
  have hB : Tendsto (fun n ↦ (ginibreFlatEdgeTheta (l n+1)*P n*(ginibreFlatEdgeTheta (l n+1))ᴴ)
      (j n) (i n)) atTop (𝓝 ((P₀ k-P₀ (k+1)-(P₀ (k-1)-P₀ k))/9)) := by
    refine hDiffB.congr fun n ↦ ?_
    change _=(ginibreFlatEdgeTheta (l n+1)*P n*(ginibreFlatEdgeTheta (l n+1))ᴴ) (j n) (i n)
    rw [crossoverRankOneFlatMul_thetaAdjoint_apply,crossoverRankOneFlatTheta_mul_apply,
      crossoverRankOneFlatTheta_mul_apply]
    ring
  cases s <;> cases t
  · refine hEntry.congr' ?_
    filter_upwards [hA₀] with n hn
    rw [crossoverRankOneFlatAugmentedInverse_eq (a n) hn]
    rfl
  · have hs : Tendsto (fun n ↦ star (a n)) atTop (𝓝 (star a₀)) :=
      continuous_star.continuousAt.tendsto.comp ha
    refine ((hs.div hR hr₀).mul hDiffR).congr' ?_
    filter_upwards [hA₀] with n hn
    rw [crossoverRankOneFlatAugmentedInverse_eq (a n) hn]
    change (star (a n)/r n)*((P n (j n) (i n-1)-P n (j n) (i n))/3)=
      (star (a n)/r n)*((P n*(ginibreFlatEdgeTheta (l n+1))ᴴ) (j n) (i n))
    rw [crossoverRankOneFlatMul_thetaAdjoint_apply]
  · refine ((ha.div hR hr₀).neg.mul hDiffL).congr' ?_
    filter_upwards [hA₀] with n hn
    rw [crossoverRankOneFlatAugmentedInverse_eq (a n) hn]
    change -(a n/r n)*((P n (j n-1) (i n)-P n (j n) (i n))/3)=
      -(a n/r n)*((ginibreFlatEdgeTheta (l n+1)*P n) (j n) (i n))
    rw [crossoverRankOneFlatTheta_mul_apply]
  · refine (hF.sub (hRR.mul hB)).congr' ?_
    filter_upwards [hA₀] with n hn
    rw [crossoverRankOneFlatAugmentedInverse_eq (a n) hn]
    rfl

def crossoverRankOneRegularIntegerOffset (c : Fin 9) : ℤ :=
  ![0,-1,0,1,0,0,0,1,-1] c

theorem crossoverRankOneRegularTermTemplate_labels (n : ℕ) (c : Fin 9) :
    let u := crossoverRankOneRegularTermTemplate n c
    let v := crossoverRankOneRegularTermTemplate 0 c
    u.rowSite=v.rowSite ∧ u.colSite=v.colSite ∧ u.offset=Int.cast (crossoverRankOneRegularIntegerOffset c) := by
  fin_cases c <;> exact ⟨rfl,rfl,rfl⟩

def crossoverRankOneInfiniteRegularTraceLagCoefficient (a : ℂ) (c d : Fin 9) (k : ℤ) : ℂ :=
  let u := crossoverRankOneRegularTermTemplate 0 c
  let v := crossoverRankOneRegularTermTemplate 0 d
  crossoverRankOneInfiniteFlatAugmentedInverse a u.colSite v.rowSite (crossoverRankOneRegularIntegerOffset c-k) *
    crossoverRankOneInfiniteFlatAugmentedInverse a v.colSite u.rowSite (k+crossoverRankOneRegularIntegerOffset d)

theorem tendsto_crossoverRankOneRegularTraceLagCoefficient
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ᶠ n in atTop, δ≤1-‖a n‖^2)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) (c d : Fin 9) (k : ℤ) :
    Tendsto (fun n ↦ crossoverRankOneRegularTraceLagCoefficient (l n) (a n) c d (Int.cast k))
      atTop (𝓝 (crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ c d k)) := by
  let u := crossoverRankOneRegularTermTemplate 0 c
  let v := crossoverRankOneRegularTermTemplate 0 d
  let p := crossoverRankOneRegularIntegerOffset c
  let q := crossoverRankOneRegularIntegerOffset d
  let j (n : ℕ) : Fin (l n+1) := Int.cast k
  have hF := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁ a a₀ ha hA hBulk l hl
    j u.colSite v.rowSite (p-k)
  have hS := tendsto_crossoverRankOneFlatAugmentedInverse_int_lag hδ hδ₁ a a₀ ha hA hBulk l hl
    (fun _ ↦ 0) v.colSite u.rowSite (k+q)
  refine (hF.mul hS).congr fun n ↦ ?_
  have hc := crossoverRankOneRegularTermTemplate_labels (l n) c
  have hd := crossoverRankOneRegularTermTemplate_labels (l n) d
  dsimp only at hc hd
  dsimp only [crossoverRankOneRegularTraceLagCoefficient]
  rw [hc.1,hc.2.1,hc.2.2,hd.1,hd.2.1,hd.2.2]
  simp only [j,p,q,u,v,Int.cast_sub,Int.cast_add,zero_add]
  have h : (Int.cast k : Fin (l n+1))+(Int.cast p-Int.cast k)=Int.cast p := by abel
  rw [show (Int.cast k : Fin (l n+1))+(Int.cast (crossoverRankOneRegularIntegerOffset c)-Int.cast k)=
    Int.cast (crossoverRankOneRegularIntegerOffset c) from h]

end NHBandPoisson
