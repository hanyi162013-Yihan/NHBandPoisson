module

public import NHBandPoisson.CrossoverArcAlternatingIntegral
public import NHBandPoisson.CrossoverArcCausalTracePiecewise

/-! The bipartite transfer trace is the convergent sum of its even
alternating integrals, with the common source power factored out. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem crossoverArcAlternatingIntegral_even_mul (a b : ℝ→ℂ) (r s : ℂ)
    (n : ℕ) (t : ℝ) :
    crossoverArcAlternatingIntegral (2*n) (fun t ↦ r*a t) (fun t ↦ s*b t) t =
      (r*s)^n*crossoverArcAlternatingIntegral (2*n) a b t := by
  induction n generalizing t with
  | zero => simp [crossoverArcAlternatingIntegral]
  | succ n ih =>
    have h : 2*(n+1)=2*n+1+1 := by omega
    rw [h]
    simp only [crossoverArcAlternatingIntegral, ih]
    have hIn (u : ℝ) :
        (∫ v in (0:ℝ)..u, s*b v*((r*s)^n*crossoverArcAlternatingIntegral (2*n) a b v)) =
          (s*(r*s)^n)*(∫ v in (0:ℝ)..u,b v*crossoverArcAlternatingIntegral (2*n) a b v) := by
      simp_rw [show ∀ v : ℝ, s*b v*((r*s)^n*crossoverArcAlternatingIntegral (2*n) a b v) =
        (s*(r*s)^n)*(b v*crossoverArcAlternatingIntegral (2*n) a b v) by intros; ring]
      rw [intervalIntegral.integral_const_mul]
    simp_rw [hIn]
    have hOut (u : ℝ) :
        r*a u*((s*(r*s)^n)*(∫ v in (0:ℝ)..u,b v*crossoverArcAlternatingIntegral (2*n) a b v)) =
          (r*s)^(n+1)*(a u*(∫ v in (0:ℝ)..u,b v*crossoverArcAlternatingIntegral (2*n) a b v)) := by
      rw [pow_succ]
      ring
    simp_rw [hOut, intervalIntegral.integral_const_mul]

theorem hasSum_crossoverArcBipartiteSolution_trace_of_intervalIntegrable
    (a b : ℝ→ℂ) (Φ : ℝ→M)
    (ha : ∀ t, IntervalIntegrable a volume 0 t)
    (hb : ∀ t, IntervalIntegrable b volume 0 t)
    (hΦ : ContinuousOn Φ (Icc 0 1))
    (hSolve : ∀ t∈Icc 0 1, Φ t=1+
      (∫ s in (0:ℝ)..t, crossoverArcBipartiteCoupling (a s) (b s)*Φ s))
    {R D : ℝ} (hR : 0≤R)
    (hCn : ∀ s∈Icc 0 1, ‖crossoverArcBipartiteCoupling (a s) (b s)‖≤R)
    (hΦn : ∀ s∈Icc 0 1, ‖Φ s‖≤D) :
    HasSum (fun n : ℕ ↦ crossoverArcAlternatingIntegral (2*n) a b 1+
      crossoverArcAlternatingIntegral (2*n) b a 1) (Φ 1).trace := by
  let C (s : ℝ) := crossoverArcBipartiteCoupling (a s) (b s)
  have hC (t : ℝ) : IntervalIntegrable C volume 0 t :=
    intervalIntegrable_crossoverArcBipartiteCoupling a b (ha t) (hb t)
  have h := hasSum_crossoverArcVolterraWord_of_integrable_solution C Φ hC hΦ hSolve hR hCn hΦn
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  let L : M→L[ℂ]ℂ :=
    ({ toFun := Matrix.trace
       map_add' := Matrix.trace_add
       map_smul' := fun c X ↦ Matrix.trace_smul c X } : M→ₗ[ℂ]ℂ).toContinuousLinearMap
  have hTrace := L.hasSum h
  let F (n : ℕ) := (crossoverArcVolterraWord C n 1).trace
  change HasSum F (Φ 1).trace at hTrace
  have hE (n : ℕ) : F (2*n)=crossoverArcAlternatingIntegral (2*n) a b 1+
      crossoverArcAlternatingIntegral (2*n) b a 1 := by
    unfold F C
    rw [crossoverArcVolterraWord_bipartite_eq_of_intervalIntegrable a b ha hb]
    have hMod : (2*n)%2=0 := by omega
    simp [hMod, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hO (n : ℕ) : F (2*n+1)=0 := by
    unfold F C
    rw [crossoverArcVolterraWord_bipartite_eq_of_intervalIntegrable a b ha hb]
    simp [crossoverArcBipartiteCoupling, Matrix.trace, Fin.sum_univ_two]
  have hEv : Summable (fun n ↦ F (2*n)) :=
    hTrace.summable.comp_injective (fun i j h ↦ by omega)
  have hOd : Summable (fun n ↦ F (2*n+1)) :=
    hTrace.summable.comp_injective (fun i j h ↦ by omega)
  have hSum := hEv.congr hE
  have hEq : (∑' n : ℕ, (crossoverArcAlternatingIntegral (2*n) a b 1+
      crossoverArcAlternatingIntegral (2*n) b a 1))=(Φ 1).trace := by
    rw [← hTrace.tsum_eq, ← tsum_even_add_odd hEv hOd]
    simp [hE,hO]
  rw [← hEq]
  exact hSum.hasSum

theorem hasSum_crossoverArcBipartiteSolution_trace (a b : ℝ→ℂ) (Φ : ℝ→M)
    (ha : Continuous a) (hb : Continuous b) (hΦ : ContinuousOn Φ (Icc 0 1))
    (hSolve : ∀ t∈Icc 0 1, Φ t=1+
      (∫ s in (0:ℝ)..t, crossoverArcBipartiteCoupling (a s) (b s)*Φ s))
    {R D : ℝ} (hR : 0≤R)
    (hCn : ∀ s∈Icc 0 1, ‖crossoverArcBipartiteCoupling (a s) (b s)‖≤R)
    (hΦn : ∀ s∈Icc 0 1, ‖Φ s‖≤D) :
    HasSum (fun n : ℕ ↦ crossoverArcAlternatingIntegral (2*n) a b 1+
      crossoverArcAlternatingIntegral (2*n) b a 1) (Φ 1).trace :=
  hasSum_crossoverArcBipartiteSolution_trace_of_intervalIntegrable a b Φ
    (ha.intervalIntegrable 0) (hb.intervalIntegrable 0) hΦ hSolve hR hCn hΦn

theorem crossoverArcBipartiteResponse_det_eq_alternatingSeries_off_countable
    (r s : ℂ) (hrs : r*s≠0) (p q : ℝ→ℂ) (Φ : ℝ→M) (h₀ : Φ 0=1)
    (hp : ∀ t, IntervalIntegrable p volume 0 t)
    (hq : ∀ t, IntervalIntegrable q volume 0 t)
    {S : Set ℝ} (hS : S.Countable) (hY : ContinuousOn Φ (Icc 0 1))
    (hΦ : ∀ t∈Ioo (0:ℝ) 1 \ S, HasDerivAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) t)
    {R : ℝ} (hR : ∀ t∈Icc 0 1, ‖crossoverArcBipartiteCoupling (r*q t) (s*p t)‖≤R) :
    (∫ t in (0:ℝ)..1, Matrix.diagonal ![p t,q t]*Φ t).det =
      ∑' n : ℕ, (r*s)^n*(crossoverArcAlternatingIntegral (2*(n+1)) q p 1+
        crossoverArcAlternatingIntegral (2*(n+1)) p q 1) := by
  let a (t : ℝ) := r*q t
  let b (t : ℝ) := s*p t
  let C (t : ℝ) := crossoverArcBipartiteCoupling (a t) (b t)
  have ha (t : ℝ) : IntervalIntegrable a volume 0 t := (hq t).const_mul r
  have hb (t : ℝ) : IntervalIntegrable b volume 0 t := (hp t).const_mul s
  have hC (t : ℝ) : IntervalIntegrable C volume 0 t :=
    intervalIntegrable_crossoverArcBipartiteCoupling a b (ha t) (hb t)
  have hEq (t : ℝ) :
      crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]=C t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, a, b, crossoverArcBipartiteCoupling, Matrix.mul_diagonal]
  have hSolve (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Φ t=1+(∫ u in (0:ℝ)..t, C u*Φ u) := by
    have hSub : Icc (0:ℝ) t⊆Icc 0 1 := Icc_subset_Icc_right ht.2
    have hI : IntervalIntegrable (fun u ↦ C u*Φ u) volume 0 t := by
      apply (hC t).mul_continuousOn
      rw [uIcc_of_le ht.1]
      exact hY.mono hSub
    have h := integral_eq_of_hasDerivAt_off_countable_of_le Φ _ ht.1 hS (hY.mono hSub)
      (fun u hu ↦ by
        have hu' : u∈Ioo (0:ℝ) 1 \ S := ⟨⟨hu.1.1,hu.1.2.trans_le ht.2⟩,hu.2⟩
        simpa only [hEq] using hΦ u hu') hI
    rw [h, h₀]
    abel
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hY
  have hR₀ : 0≤R := (norm_nonneg (C 0)).trans (hR 0 ⟨le_rfl,zero_le_one⟩)
  have hTrace := hasSum_crossoverArcBipartiteSolution_trace_of_intervalIntegrable
    a b Φ ha hb hY hSolve hR₀ hR hD
  let F (n : ℕ) := crossoverArcAlternatingIntegral (2*n) a b 1+
    crossoverArcAlternatingIntegral (2*n) b a 1
  change HasSum F (Φ 1).trace at hTrace
  have hF₀ : F 0=2 := by simp [F, crossoverArcAlternatingIntegral, one_add_one_eq_two]
  have hTail : (Φ 1).trace-2 = ∑' n : ℕ, F (n+1) := by
    rw [← hTrace.tsum_eq, ← hTrace.summable.sum_add_tsum_nat_add 1, Finset.sum_range_one, hF₀]
    abel
  have hCoeff (n : ℕ) :
      F (n+1)=(r*s)*((r*s)^n*(crossoverArcAlternatingIntegral (2*(n+1)) q p 1+
        crossoverArcAlternatingIntegral (2*(n+1)) p q 1)) := by
    unfold F a b
    rw [crossoverArcAlternatingIntegral_even_mul, crossoverArcAlternatingIntegral_even_mul,
      mul_comm s r, pow_succ]
    ring
  simp_rw [hCoeff, tsum_mul_left] at hTail
  apply mul_left_cancel₀ hrs
  have hI : IntervalIntegrable (fun t ↦ Matrix.diagonal ![p t,q t]*Φ t) volume 0 1 := by
    apply (intervalIntegrable_crossoverArcBipartiteDiagonal p q (hp 1) (hq 1)).mul_continuousOn
    rwa [uIcc_of_le zero_le_one]
  rw [crossoverArcBipartiteResponse_det_trace_off_countable r s p q Φ h₀ hS hY hΦ hI]
  exact hTail

theorem crossoverArcBipartiteResponse_det_eq_alternatingSeries (r s : ℂ) (hrs : r*s≠0)
    (p q : ℝ→ℂ) (Φ : ℝ→M) (h₀ : Φ 0=1) (hp : Continuous p) (hq : Continuous q)
    (hΦ : ∀ t∈Icc (0:ℝ) 1, HasDerivWithinAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) (Icc (0:ℝ) 1) t) :
    (∫ t in (0:ℝ)..1, Matrix.diagonal ![p t,q t]*Φ t).det =
      ∑' n : ℕ, (r*s)^n*(crossoverArcAlternatingIntegral (2*(n+1)) q p 1+
        crossoverArcAlternatingIntegral (2*(n+1)) p q 1) := by
  have hC : Continuous (fun t ↦ crossoverArcBipartiteCoupling (r*q t) (s*p t)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have ha : Continuous (fun t ↦ r*q t) := continuous_const.mul hq
    have hb : Continuous (fun t ↦ s*p t) := continuous_const.mul hp
    fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling, ha, hb, continuous_const]
  obtain ⟨R,hR⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hC.continuousOn
  apply crossoverArcBipartiteResponse_det_eq_alternatingSeries_off_countable r s hrs p q Φ h₀
    (hp.intervalIntegrable 0) (hq.intervalIntegrable 0) (S:=∅) Set.countable_empty
    (fun t ht ↦ (hΦ t ht).continuousWithinAt) _ hR
  intro t ht
  exact (hΦ t (mem_Icc_of_Ioo ht.1)).hasDerivAt (Icc_mem_nhds ht.1.1 ht.1.2)

end NHBandPoisson
