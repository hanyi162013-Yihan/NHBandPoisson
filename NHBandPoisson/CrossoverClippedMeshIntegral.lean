module

public import NHBandPoisson.CrossoverMeshIntegral
public import NHBandPoisson.CrossoverBrownianMatrixMeshInterval

/-! The mesh approximation integrates a continuous coefficient over
any subinterval, including the two partial grid cells. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace NHBandPoisson

set_option maxHeartbeats 9300000 in
theorem tendsto_crossoverGrid_clippedIntegral (f : C(unitInterval,ℝ)) {s t : unitInterval}
    (hst : s≤t) :
    let c := crossoverUnitIntervalClip s t
    Tendsto (fun m : ℕ ↦ ∑ j : Fin (m+1),
      ((c (crossoverGridEndpoint m j.succ):ℝ)-(c (crossoverGridEndpoint m j.castSucc):ℝ))*
        f (crossoverGridEndpoint m j.castSucc)) atTop
      (𝓝 (∫ x : ℝ in (s:ℝ)..(t:ℝ),f (projIcc 0 1 zero_le_one x))) := by
  intro c
  let p : ℝ→unitInterval := projIcc 0 1 zero_le_one
  let F : ℝ→ℝ := f ∘ p
  have hF : Continuous F := f.continuous.comp continuous_projIcc
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hδ)
  refine ⟨N,fun m hm ↦ ?_⟩
  let d := (m+1:ℝ)
  let u (j : ℕ) := (j:ℝ)/d
  let v (j : ℕ) := max (s:ℝ) (min (t:ℝ) (u j))
  let A (j : ℕ) := (v (j+1)-v j)*F (u j)
  let B (j : ℕ) := ∫ x in v j..v (j+1),F x
  have hd : 0<d := by unfold d; positivity
  have hvStart : v 0=s := by
    unfold v u
    rw [Nat.cast_zero,zero_div,min_eq_right t.2.1,max_eq_left s.2.1]
  have hvEnd : v (m+1)=t := by
    have hu : u (m+1)=1 := by simp [u,d,hd.ne']
    unfold v
    rw [hu,min_eq_left t.2.2,max_eq_right (show (s:ℝ)≤t from hst)]
  have huLen (j : ℕ) : u (j+1)-u j=1/d := by
    simp only [u,Nat.cast_succ]
    rw [← sub_div]
    ring
  have hu (j : ℕ) : u j≤u (j+1) := sub_nonneg.mp (by rw [huLen]; positivity)
  have hv (j : ℕ) : v j≤v (j+1) := max_le_max le_rfl (min_le_min le_rfl (hu j))
  have hUG (j : Fin (m+1)) : F (u j)=f (crossoverGridEndpoint m j.castSucc) := by
    have h : u j∈Icc (0:ℝ) 1 := (crossoverGridEndpoint m j.castSucc).2
    change f (projIcc 0 1 zero_le_one (u j))=_
    rw [projIcc_of_mem zero_le_one h]
    rfl
  have hSumA : (∑ j : Fin (m+1),
      ((c (crossoverGridEndpoint m j.succ):ℝ)-(c (crossoverGridEndpoint m j.castSucc):ℝ))*
        f (crossoverGridEndpoint m j.castSucc))=∑ j ∈ Finset.range (m+1),A j := by
    rw [← Fin.sum_univ_eq_sum_range A]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hUG j]
    rfl
  have hI (j : ℕ) : IntervalIntegrable F volume (v j) (v (j+1)) := hF.intervalIntegrable _ _
  have hSumB : (∫ x in (s:ℝ)..(t:ℝ),F x)=∑ j∈Finset.range (m+1),B j := by
    unfold B
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ ↦ hI j),hvStart,hvEnd]
  have hNear (j : ℕ) (hj : j∈Finset.range (m+1)) (x : ℝ) (hx : x∈Ι (v j) (v (j+1))) :
      ‖F (u j)-F x‖≤ε/2 := by
    rw [uIoc_of_le (hv j)] at hx
    have hs : (s:ℝ)≤u (j+1) := by
      by_contra! h
      have he : v (j+1)=s := max_eq_left ((min_le_right _ _).trans h.le)
      exact (not_lt_of_ge ((hx.2.trans he.le).trans (le_max_left (s:ℝ) (min (t:ℝ) (u j))))) hx.1
    have ht' : u j≤(t:ℝ) := by
      by_contra! h
      have he : v j=t := by unfold v; rw [min_eq_left h.le,max_eq_right (show (s:ℝ)≤t from hst)]
      have hv' : v (j+1)≤t := max_le (show (s:ℝ)≤t from hst) (min_le_left _ _)
      exact (not_lt_of_ge (hx.2.trans hv')) (he ▸ hx.1)
    have huj : u j≤v j := by
      unfold v
      rw [min_eq_right ht']
      exact le_max_right _ _
    have h₁ : u j≤x := huj.trans hx.1.le
    have h₂ : x≤u (j+1) := hx.2.trans (max_le hs (min_le_right _ _))
    have h₀ : 0≤u j := by unfold u; positivity
    have hTop : u (j+1)≤1 := (div_le_one hd).mpr (by
      unfold d
      exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    have hDist : dist (p (u j)) (p x)<δ := by
      rw [show p (u j)=⟨u j,⟨h₀,(hu j).trans hTop⟩⟩ from
          projIcc_of_mem zero_le_one ⟨h₀,(hu j).trans hTop⟩,
        show p x=⟨x,⟨h₀.trans h₁,h₂.trans hTop⟩⟩ from
          projIcc_of_mem zero_le_one ⟨h₀.trans h₁,h₂.trans hTop⟩]
      change dist (u j) x<δ
      rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact (sub_le_sub_right h₂ _).trans_lt ((huLen j).symm ▸ hN m hm)
    exact (hU hDist).le
  have hError (j : ℕ) (hj : j∈Finset.range (m+1)) :
      ‖A j-B j‖≤(ε/2)*(v (j+1)-v j) := by
    have hConst : (∫ _ : ℝ in v j..v (j+1),F (u j))=A j := intervalIntegral.integral_const (F (u j))
    rw [← hConst,← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hI j)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (hNear j hj)
    rwa [abs_of_nonneg (sub_nonneg.mpr (hv j))] at h
  change dist _ (∫ x in (s:ℝ)..(t:ℝ),F x)<ε
  rw [hSumA,hSumB,dist_eq_norm,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈Finset.range (m+1),‖A j-B j‖ := norm_sum_le _ _
    _ ≤ ∑ j∈Finset.range (m+1),(ε/2)*(v (j+1)-v j) := Finset.sum_le_sum hError
    _ = (ε/2)*((t:ℝ)-(s:ℝ)) := by
      rw [← Finset.mul_sum,Finset.sum_range_sub,hvStart,hvEnd]
    _ < ε := by
      have hst' : (t:ℝ)-(s:ℝ)≤1 := (sub_le_self _ s.2.1).trans t.2.2
      nlinarith only [mul_le_mul_of_nonneg_left hst' (by positivity : 0≤ε/2),hε]

end NHBandPoisson
