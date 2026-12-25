module

public import NHBandPoisson.PathPotential
public import NHBandPoisson.GibbsScore

/-! The symmetric curvature bound for the open-path energy includes
the endpoints, where there is only one incident bond. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

private theorem ratioEnergy_symmetric_upper {q l r : ℝ} (hq : 0≤q) (hq' : q≤1)
    (hl : 0≤l) (hr : 0≤r) (u v : ℝ) :
    ratioEnergy q (1+l*Real.exp (-u)+r*Real.exp v)+
      ratioEnergy q (1+l*Real.exp u+r*Real.exp (-v))≤
      2*ratioEnergy q (1+l+r)+7*(u^2+v^2) := by
  let L (t : ℝ) := l*Real.exp (-u*t)
  let R (t : ℝ) := r*Real.exp (v*t)
  let D (t : ℝ) := 1+L t+R t
  let D₁ (t : ℝ) := (-u)*L t+v*R t
  let D₂ (t : ℝ) := u^2*L t+v^2*R t
  let f (t : ℝ) := ratioEnergy q (D t)
  let d (t : ℝ) := ratioEnergySlope q (D t)*D₁ t
  let dd (t : ℝ) := ratioEnergyCurvature q (D t)*(D₁ t)^2+ratioEnergySlope q (D t)*D₂ t
  have hL₀ (t : ℝ) : 0≤L t := mul_nonneg hl (Real.exp_nonneg _)
  have hR₀ (t : ℝ) : 0≤R t := mul_nonneg hr (Real.exp_nonneg _)
  have hD₀ (t : ℝ) : 0<D t := by unfold D; linarith only [hL₀ t,hR₀ t]
  have hL (t : ℝ) : HasDerivAt L ((-u)*L t) t := by
    have h := (((Real.hasDerivAt_exp (-u*t)).comp t ((hasDerivAt_id t).const_mul (-u))).const_mul l)
    convert h using 1
    · simp only [L,Function.comp_apply]
    · unfold L
      simp only [mul_one]
      ring
  have hR (t : ℝ) : HasDerivAt R (v*R t) t := by
    have h := (((Real.hasDerivAt_exp (v*t)).comp t ((hasDerivAt_id t).const_mul v)).const_mul r)
    convert h using 1
    · simp only [R,Function.comp_apply]
    · unfold R
      simp only [mul_one]
      ring
  have hD (t : ℝ) : HasDerivAt D (D₁ t) t := ((hL t).const_add (1:ℝ)).add (hR t)
  have hD₁ (t : ℝ) : HasDerivAt D₁ (D₂ t) t := by
    convert ((hL t).const_mul (-u)).add ((hR t).const_mul v) using 1
    unfold D₂
    ring
  have hf (t : ℝ) : HasDerivAt f (d t) t :=
    (hasDerivAt_ratioEnergy (s := q) (hD₀ t).ne').comp t (hD t)
  have hd (t : ℝ) : HasDerivAt d (dd t) t := by
    have h := ((hasDerivAt_ratioEnergySlope (s := q) (hD₀ t).ne').comp t (hD t)).mul (hD₁ t)
    convert h using 1
    · rfl
    · unfold dd
      simp only [Function.comp_apply]
      ring
  have hdd (t : ℝ) : dd t≤7*(u^2+v^2) := (le_abs_self _).trans
    (ratioEnergyDirectionalCurvature_abs_le hq hq' (hL₀ t) (hR₀ t) u v)
  have hPlus := quadratic_upper_of_second_derivative hf hd (fun t _ ↦ hdd t)
  have hf' (t : ℝ) : HasDerivAt (fun w ↦ f (-w)) (-d (-t)) t := by
    have h := (hf (-t)).comp t (hasDerivAt_id t).neg
    convert h using 1
    · rfl
    · ring
  have hd' (t : ℝ) : HasDerivAt (fun w ↦ -d (-w)) (dd (-t)) t := by
    have h := ((hd (-t)).comp t (hasDerivAt_id t).neg).neg
    convert h using 1
    · rfl
    · ring
  have hMinus := quadratic_upper_of_second_derivative hf' hd' (fun t _ ↦ hdd (-t))
  simp only [neg_zero,f,D,L,R,mul_one,mul_zero,Real.exp_zero,mul_neg,neg_neg] at hPlus hMinus
  linarith only [hPlus,hMinus]

private noncomputable def incidentValue {n : ℕ} (e : Fin n ↪ Fin (n+1))
    (x : Fin n → ℝ) (b : Fin (n+1)) : ℝ :=
  ∑ i,if e i=b then x i else 0

private theorem incidentValue_eq {n : ℕ} (e : Fin n ↪ Fin (n+1)) (x : Fin n → ℝ)
    {b : Fin (n+1)} {i : Fin n} (hi : e i=b) : incidentValue e x b=x i := by
  unfold incidentValue
  rw [Finset.sum_eq_single i,ite_eq_left hi]
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (e.injective (h.trans hi.symm)))
  · simp

private theorem incidentValue_zero_of_no_edge {n : ℕ} (e : Fin n ↪ Fin (n+1))
    (x : Fin n → ℝ) {b : Fin (n+1)} (hb : ¬ ∃ i,e i=b) : incidentValue e x b=0 :=
  Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun hi ↦ hb ⟨i,hi⟩)

private theorem incidentValue_exp_add {n : ℕ} (e : Fin n ↪ Fin (n+1))
    (x y : Fin n → ℝ) (b : Fin (n+1)) :
    incidentValue e (fun i ↦ Real.exp (x i+y i)) b=
      incidentValue e (fun i ↦ Real.exp (x i)) b*Real.exp (incidentValue e y b) := by
  by_cases h : ∃ i,e i=b
  · obtain ⟨i,hi⟩ := h
    simp only [incidentValue_eq e _ hi, Real.exp_add]
  · simp only [incidentValue_zero_of_no_edge e _ h,zero_mul]

private theorem incidentValue_neg {n : ℕ} (e : Fin n ↪ Fin (n+1))
    (x : Fin n → ℝ) (b : Fin (n+1)) : incidentValue e (-x) b= -incidentValue e x b := by
  unfold incidentValue
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by split <;> simp [Pi.neg_apply])

private theorem sum_incidentValue_sq {n : ℕ} (e : Fin n ↪ Fin (n+1)) (x : Fin n → ℝ) :
    (∑ b,incidentValue e x b^2)=∑ i,x i^2 := by
  have h (b : Fin (n+1)) : incidentValue e x b^2=incidentValue e (fun i ↦ x i^2) b := by
    by_cases h : ∃ i,e i=b
    · obtain ⟨i,hi⟩ := h
      simp only [incidentValue_eq e _ hi]
    · simp only [incidentValue_zero_of_no_edge e _ h,zero_pow (by decide : (2:ℕ)≠0)]
  simp_rw [h,incidentValue]
  rw [Finset.sum_comm]
  simp

theorem openPathPotential_symmetric_upper {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq : ∀ i,0≤q i) (hq' : ∀ i,q i≤1) (y h : Fin n → ℝ) :
    openPathPotential q (y+h)+openPathPotential q (y-h)≤
      2*openPathPotential q y+14*∑ i,h i^2 := by
  let eL : Fin n ↪ Fin (n+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  let eR : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let l (b : Fin (n+1)) := incidentValue eL h b
  let r (b : Fin (n+1)) := incidentValue eR h b
  have hLeft (k : Fin n → ℝ) (b : Fin (n+1)) :
      openPathVertexLeft (y+k) b=openPathVertexLeft y b*Real.exp (-incidentValue eL k b) := by
    change incidentValue eL (fun i ↦ Real.exp (-(y i+k i))) b=
      incidentValue eL (fun i ↦ Real.exp (-y i)) b*Real.exp (-incidentValue eL k b)
    simpa only [Pi.neg_apply,neg_add,incidentValue_neg] using
      (incidentValue_exp_add eL (-y) (-k) b)
  have hRight (k : Fin n → ℝ) (b : Fin (n+1)) :
      openPathVertexRight (y+k) b=openPathVertexRight y b*Real.exp (incidentValue eR k b) :=
    incidentValue_exp_add eR y k b
  have hPoint (b : Fin (n+1)) :
      ratioEnergy (q b) (openPathVertexRatio (y+h) b)+ratioEnergy (q b) (openPathVertexRatio (y-h) b)≤
        2*ratioEnergy (q b) (openPathVertexRatio y b)+7*(l b^2+r b^2) := by
    have hL : 0≤openPathVertexLeft y b := Finset.sum_nonneg fun _ _ ↦ by split <;> positivity
    have hR : 0≤openPathVertexRight y b := Finset.sum_nonneg fun _ _ ↦ by split <;> positivity
    unfold openPathVertexRatio
    rw [hLeft,hRight,sub_eq_add_neg y h,hLeft,hRight,incidentValue_neg,incidentValue_neg,neg_neg]
    exact ratioEnergy_symmetric_upper (hq b) (hq' b) hL hR (l b) (r b)
  unfold openPathPotential
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun b _ ↦ hPoint b).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  unfold l r
  rw [sum_incidentValue_sq,sum_incidentValue_sq]
  ring

end NHBandPoisson
