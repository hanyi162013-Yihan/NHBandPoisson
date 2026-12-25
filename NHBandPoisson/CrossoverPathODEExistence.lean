module

public import NHBandPoisson.CrossoverPathODE

/-! A continuous matrix coefficient gives a solution on the entire
unit interval. The local Picard–Lindelöf solutions are joined at the
endpoints of a finite partition. -/

@[expose] public noncomputable section

open Matrix Set Metric
open scoped Matrix.Norms.L2Operator NNReal Topology

namespace NHBandPoisson

section

variable {E : Type*} [NormedRing E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_crossoverLinearODE_on_short_interval (C : ℝ → E) {a b : ℝ}
    (hab : a≤b) (hC : ContinuousOn C (Icc a b)) {K : ℝ≥0}
    (hK : ∀ t∈Icc a b, ‖C t‖≤K) (hShort : 2*(K:ℝ)*(b-a)≤1) (x : E) :
    ∃ f : ℝ → E, f a=x ∧ ∀ t∈Icc a b, HasDerivWithinAt f (C t*f t) (Icc a b) t := by
  let a₀ : Icc a b := ⟨a,le_rfl,hab⟩
  let R : ℝ≥0 := ‖x‖₊+1
  let L : ℝ≥0 := 2*K*R
  have hLip (t : ℝ) (ht : t∈Icc a b) : LipschitzWith K (fun y : E ↦ C t*y) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))
  have hBound (t : ℝ) (ht : t∈Icc a b) (y : E) (hy : y∈closedBall x R) : ‖C t*y‖≤L := by
    have hy₀ : ‖y-x‖≤(R:ℝ) := by simpa only [mem_closedBall,dist_eq_norm] using hy
    have hY : ‖y‖≤2*(R:ℝ) := by
      refine (norm_le_norm_sub_add y x).trans ?_
      have hX : ‖x‖≤(R:ℝ) := by unfold R; simp
      linarith only [hy₀,hX]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hK t ht) hY (norm_nonneg _) K.coe_nonneg).trans_eq (by
      unfold L
      push_cast
      ring))
  have hT : (L:ℝ)*max (b-a₀.val) (a₀.val-a)≤(R:ℝ)-0 := by
    change (L:ℝ)*max (b-a) (a-a)≤(R:ℝ)-0
    rw [sub_self,max_eq_left (sub_nonneg.mpr hab),sub_zero]
    calc
      _ = (2*(K:ℝ)*(b-a))*(R:ℝ) := by unfold L; push_cast; ring
      _ ≤ _ := mul_le_of_le_one_left R.coe_nonneg hShort
  have hPicard : IsPicardLindelof (fun t y ↦ C t*y) a₀ x R 0 L K :=
    ⟨fun t ht ↦ (hLip t ht).lipschitzOnWith,fun y _ ↦ hC.mul continuousOn_const,hBound,hT⟩
  exact hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [CompleteSpace E] in
private theorem exists_crossoverLinearODE_glue (C : ℝ → E) {a b : ℝ} (ha : 0≤a) (hab : a≤b)
    (f g : ℝ → E) (hfg : f a=g a)
    (hf : ∀ t∈Icc (0:ℝ) a, HasDerivWithinAt f (C t*f t) (Icc (0:ℝ) a) t)
    (hg : ∀ t∈Icc a b, HasDerivWithinAt g (C t*g t) (Icc a b) t) :
    ∃ H : ℝ → E, H 0=f 0 ∧ ∀ t∈Icc (0:ℝ) b, HasDerivWithinAt H (C t*H t) (Icc (0:ℝ) b) t := by
  let H (t : ℝ) := if t≤a then f t else g t
  refine ⟨H,ite_eq_left ha,?_⟩
  intro t ht
  have hL (u : ℝ) (hu : u∈Icc (0:ℝ) a) : H u=f u := ite_eq_left hu.2
  have hR (u : ℝ) (hu : u∈Icc a b) : H u=g u := by
    unfold H
    by_cases hu' : u≤a
    · rw [le_antisymm hu' hu.1,ite_eq_left le_rfl,hfg]
    · rw [ite_eq_right hu']
  have h₁ : HasDerivWithinAt H (C t*H t) (Icc (0:ℝ) a) t := by
    by_cases ht' : t∈Icc (0:ℝ) a
    · rw [hL t ht']
      exact (hf t ht').congr_of_mem hL ht'
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  have h₂ : HasDerivWithinAt H (C t*H t) (Icc a b) t := by
    by_cases ht' : t∈Icc a b
    · rw [hR t ht']
      exact (hg t ht').congr_of_mem hR ht'
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  simpa only [Icc_union_Icc_eq_Icc ha hab] using h₁.union h₂

theorem exists_crossoverLinearODE (C : ℝ → E) (hC : ContinuousOn C (Icc (0:ℝ) 1)) (x : E) :
    ∃ f : ℝ → E, f 0=x ∧ ∀ t∈Icc (0:ℝ) 1, HasDerivWithinAt f (C t*f t) (Icc (0:ℝ) 1) t := by
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,by norm_num⟩ hC.norm
  let K := ‖C s‖₊
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K:ℝ))
  have hN₀ : 0<(N:ℝ) := lt_of_le_of_lt (by positivity) hN
  let T (j : ℕ) : ℝ := (j:ℝ)/N
  have hT₀ : T 0=0 := by unfold T; simp
  have hTN : T N=1 := div_self hN₀.ne'
  have hMono : Monotone T := fun i j hij ↦ div_le_div_of_nonneg_right (by exact_mod_cast hij) hN₀.le
  have hStep (j : ℕ) : 2*(K:ℝ)*(T (j+1)-T j)≤1 := by
    have ht : T (j+1)-T j=1/N := by unfold T; push_cast; ring
    rw [ht,mul_one_div]
    exact (div_le_one hN₀).mpr hN.le
  have H (j : ℕ) (hj : j≤N) :
      ∃ f : ℝ → E, f 0=x ∧ ∀ t∈Icc (0:ℝ) (T j), HasDerivWithinAt f (C t*f t) (Icc (0:ℝ) (T j)) t := by
    induction j with
    | zero =>
      refine ⟨fun _ ↦ x,rfl,fun t ht ↦ ?_⟩
      rw [hT₀,Icc_self]
      exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton
    | succ j ih =>
      obtain ⟨f,hf₀,hf⟩ := ih (Nat.le_of_succ_le hj)
      have hSub : Icc (T j) (T (j+1))⊆Icc (0:ℝ) 1 := by
        apply Icc_subset_Icc
        · simpa only [hT₀] using hMono (Nat.zero_le j)
        · simpa only [hTN] using hMono hj
      have hOrd : T j≤T (j+1) := hMono (Nat.le_succ _)
      obtain ⟨g,hg₀,hg⟩ := exists_crossoverLinearODE_on_short_interval C hOrd (hC.mono hSub) (K:=K)
        (fun u hu ↦ show ‖C u‖≤‖C s‖ from hmax (hSub hu)) (hStep j) (f (T j))
      have h₀ : 0≤T j := by simpa only [hT₀] using hMono (Nat.zero_le j)
      obtain ⟨g₀,hg₁,hg₂⟩ := exists_crossoverLinearODE_glue C h₀ hOrd f g hg₀.symm hf hg
      exact ⟨g₀,hg₁.trans hf₀,hg₂⟩
  simpa only [hTN] using H N le_rfl

end

theorem exists_crossoverPathSolves {k : ℕ} (τ : ℝ)
    (D A : Matrix (Fin k) (Fin k) ℂ) (F : ℝ → Matrix (Fin k) (Fin k) ℂ)
    (U : ℝ → ComplexUnitary (Fin k))
    (hC : ContinuousOn (fun s ↦ crossoverPathCoefficient τ D A (F s) (U s)) (Icc (0:ℝ) 1)) :
    ∃ Φ, CrossoverPathSolves τ D A F U Φ :=
  exists_crossoverLinearODE _ hC 1

end NHBandPoisson
