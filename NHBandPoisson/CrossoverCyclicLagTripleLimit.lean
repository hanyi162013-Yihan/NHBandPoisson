module

public import NHBandPoisson.CrossoverCompactPeriodizedCubic
public import NHBandPoisson.CrossoverCompactVaryingGeometricLimits

/-! Products of three adjacent lag covariances have a two-sided
geometric limit. The offsets 0, 1 and 2 encode lags -1, 0 and 1. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

def crossoverAdjacentCubicLagFactors (r : ℝ) (d : Fin 3→Fin 3) : ℝ :=
  (∏ i, if d i=1 then (1:ℝ) else r)+
    ((∏ i,r^(d i).val)+(∏ i,r^(2-(d i).val)))/(1-r^3)

def crossoverCyclicLagTriple (r : ℝ) (N : ℕ) (d : Fin 3→Fin 3) : ℝ :=
  let x := crossoverCompactPeriodizedAR r (N+1)
  (∏ i, x (if d i=1 then 0 else 1))+
    ∑ j∈Finset.range N, ∏ i,x (j+(d i).val)

private theorem sum_range_pow_reflect_eq (r : ℝ) (N : ℕ) :
    (∑ j∈Finset.range N,r^(N-1-j))=∑ j∈Finset.range N,r^j := by
  simpa only [Nat.sub_sub] using Finset.sum_range_reflect (fun j : ℕ ↦ r^j) N

set_option maxHeartbeats 5000000 in
theorem crossoverCyclicLagTriple_eq_geometric (r : ℝ) (N : ℕ) (d : Fin 3→Fin 3) :
    let x := crossoverCompactPeriodizedAR r (N+1)
    let a (i : Fin 3) := r^(d i).val
    let b (i : Fin 3) := r^(2-(d i).val)
    crossoverCyclicLagTriple r N d=(∏ i,x (if d i=1 then 0 else 1))+
      ((∏ i,a i)+(∏ i,b i))*(∑ j∈Finset.range N,(r^3)^j)+
      ((a 0*a 1*b 2+a 0*b 1*a 2+b 0*a 1*a 2)+
        (a 0*b 1*b 2+b 0*a 1*b 2+b 0*b 1*a 2))*
        (r^(N-1)*(∑ j∈Finset.range N,r^j)) := by
  intro x a b
  let A := ∏ i,a i
  let B := ∏ i,b i
  let C := a 0*a 1*b 2+a 0*b 1*a 2+b 0*a 1*a 2
  let D := a 0*b 1*b 2+b 0*a 1*b 2+b 0*b 1*a 2
  have hTerm (j : ℕ) (hj : j∈Finset.range N) :
      (∏ i,x (j+(d i).val))=A*(r^3)^j+B*(r^3)^(N-1-j)+
        C*(r^(N-1)*r^j)+D*(r^(N-1)*r^(N-1-j)) := by
    have hj' := Finset.mem_range.mp hj
    have hx (i : Fin 3) : x (j+(d i).val)=a i*r^j+b i*r^(N-1-j) := by
      have hi := (d i).isLt
      change r^(j+(d i).val)+r^(N+1-(j+(d i).val))=_
      rw [show N+1-(j+(d i).val)=(2-(d i).val)+(N-1-j) by omega,pow_add,pow_add]
      unfold a b
      ring
    have hR : r^j*r^(N-1-j)=r^(N-1) := by rw [← pow_add,show j+(N-1-j)=N-1 by omega]
    simp only [hx,A,B,Fin.prod_univ_three,pow_right_comm (a:=r) (m:=3)]
    unfold C D
    linear_combination (a 0*a 1*b 2+a 0*b 1*a 2+b 0*a 1*a 2)*r^j*hR+
      (a 0*b 1*b 2+b 0*a 1*b 2+b 0*b 1*a 2)*r^(N-1-j)*hR
  unfold crossoverCyclicLagTriple
  change (∏ i,x (if d i=1 then 0 else 1))+
    (∑ j∈Finset.range N,∏ i,x (j+(d i).val))=_
  rw [Finset.sum_congr rfl hTerm]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_range_pow_reflect_eq]
  change _=(∏ i,x (if d i=1 then 0 else 1))+
    (A+B)*(∑ j∈Finset.range N,(r^3)^j)+(C+D)*(r^(N-1)*(∑ j∈Finset.range N,r^j))
  ring

theorem tendsto_sum_range_geometric_varying {r : ℕ→ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr₀ : |r₀|<1) {N : ℕ→ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ ∑ j∈Finset.range (N n),(r n)^j) atTop (𝓝 (1/(1-r₀))) := by
  have h₀ : 1-r₀≠0 := by have h := (abs_lt.mp hr₀).2; linarith
  have h := ((tendsto_pow_varying_crossoverCompact hr hr₀ hN).const_sub 1).div (hr.const_sub 1) h₀
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hr.abs.eventually_lt_const hr₀] with n hn
  have hne : 1-r n≠0 := by have h := (abs_lt.mp hn).2; linarith
  exact ((eq_div_iff hne).mpr (geom_sum_mul_neg _ _)).symm

set_option maxHeartbeats 6500000 in
theorem tendsto_crossoverCyclicLagTriple {r : ℕ→ℝ} {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀))
    (hr₀ : |r₀|<1) {N : ℕ→ℕ} (hN : Tendsto N atTop atTop) (d : Fin 3→Fin 3) :
    Tendsto (fun n ↦ crossoverCyclicLagTriple (r n) (N n) d)
      atTop (𝓝 (crossoverAdjacentCubicLagFactors r₀ d)) := by
  let x (n : ℕ) := crossoverCompactPeriodizedAR (r n) (N n+1)
  have hP : Tendsto (fun n ↦ N n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hN
  have hM : Tendsto (fun n ↦ N n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [(tendsto_atTop.1 hN) (j+1)] with n hn
    omega
  have hX₀ : Tendsto (fun n ↦ x n 0) atTop (𝓝 1) := by
    simpa only [x,crossoverCompactPeriodizedAR,pow_zero,Nat.sub_zero,add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_pow_varying_crossoverCompact hr hr₀ hP)
  have hX₁ : Tendsto (fun n ↦ x n 1) atTop (𝓝 r₀) := by
    simpa only [x,crossoverCompactPeriodizedAR,pow_one,Nat.add_sub_cancel,add_zero] using
      hr.add (tendsto_pow_varying_crossoverCompact hr hr₀ hN)
  have hX : Tendsto (fun n ↦ ∏ i, x n (if d i=1 then 0 else 1)) atTop
      (𝓝 (∏ i, if d i=1 then (1:ℝ) else r₀)) := by
    refine tendsto_finsetProd _ fun i _ ↦ ?_
    by_cases hi : d i=1
    · simpa only [hi,ite_true] using hX₀
    · simpa only [hi,ite_false] using hX₁
  have hA (i : Fin 3) := hr.pow (d i).val
  have hB (i : Fin 3) := hr.pow (2-(d i).val)
  have hR₃ : |r₀^3|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr₀ (by decide)
  have hGeom := tendsto_sum_range_geometric_varying (hr.pow 3) hR₃ hN
  have hMixed := (tendsto_pow_varying_crossoverCompact hr hr₀ hM).mul
    (tendsto_sum_range_geometric_varying hr hr₀ hN)
  have hC := (((hA 0).mul (hA 1)).mul (hB 2)).add
    ((((hA 0).mul (hB 1)).mul (hA 2)).add (((hB 0).mul (hA 1)).mul (hA 2)))
  have hD := (((hA 0).mul (hB 1)).mul (hB 2)).add
    ((((hB 0).mul (hA 1)).mul (hB 2)).add (((hB 0).mul (hB 1)).mul (hA 2)))
  have hDiag := ((tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ ↦ hA i).add
      (tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ ↦ hB i)).mul hGeom
  have h := (hX.add hDiag).add ((hC.add hD).mul hMixed)
  simp only [zero_div,mul_zero,add_zero,mul_one_div] at h
  rw [crossoverAdjacentCubicLagFactors]
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change _=crossoverCyclicLagTriple (r n) (N n) d
  rw [crossoverCyclicLagTriple_eq_geometric]
  unfold x
  ring

end NHBandPoisson
