module

public import NHBandPoisson.OpenSmallBondLogGain
public import NHBandPoisson.OpenSmallBondProbability
public import Mathlib.Analysis.SpecificLimits.Basic

/-! There is a finite open chain with an arbitrarily negative expected
endpoint logarithm, uniformly in the spectral parameter. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

variable {W n : ℕ}

theorem isOpenBondEvent_univ (W n : ℕ) : IsOpenBondEvent (Set.univ : Set (BandMatrix W (n+1))) :=
  ⟨MeasurableSet.univ,fun _ _ _ ↦ Iff.rfl⟩

theorem IsOpenBondEvent.compl {S : Set (BandMatrix W (n+1))} (hS : IsOpenBondEvent S) :
    IsOpenBondEvent Sᶜ :=
  ⟨hS.1.compl,fun A B h ↦ not_congr (hS.2 A B h)⟩

theorem IsOpenBondEvent.inter {S T : Set (BandMatrix W (n+1))}
    (hS : IsOpenBondEvent S) (hT : IsOpenBondEvent T) : IsOpenBondEvent (S∩T) :=
  ⟨hS.1.inter hT.1,fun A B h ↦ and_congr (hS.2 A B h) (hT.2 A B h)⟩

theorem isOpenBondEvent_le (W : ℕ) (j : Fin n) (t : ℝ) :
    IsOpenBondEvent {A : BandMatrix W (n+1) | openBondSquareProfile A j≤t} := by
  let S : Set (Fin n → ℝ) := {v | v j≤t}
  have h : MeasurableSet S := measurableSet_le (measurable_pi_apply j) measurable_const
  exact isOpenBondEvent_preimage h

theorem openEndpointLog_mean_le_noSmall (hW : 0<W) (hn : 0<n) (z : ℂ) (j : Fin W)
    (J : Finset (Fin n)) (hJ : ∀ e∈J, 0<e.val ∧ e.val+1<n)
    {t : ℝ} (ht : 0<t) {C : ℝ} (hC : openBondEventBlockLogBound j≤C) :
    let μ := openMatrixLaw W (n+1)
    let T := noSmallOpenBond W J (t^2)
    (∫ A, openEndpointLog z A ∂μ)≤(2*C+Real.log t)*(1-μ.real T)+C*μ.real T := by
  intro μ T
  let F := openEndpointLog (W := W) (n := n) z
  let L := 2*C+Real.log t
  have hI : Integrable F μ := by
    simpa only [Measure.restrict_univ] using
      (openBondEvent_endpointLog_le hW hn z Set.univ (isOpenBondEvent_univ W n) j).1
  have hSuccess (K : Finset (Fin n)) (hK : ∀ e∈K, 0<e.val ∧ e.val+1<n) :
      (∫ A in (noSmallOpenBond W K (t^2))ᶜ, F A ∂μ)≤L*μ.real (noSmallOpenBond W K (t^2))ᶜ := by
    classical
    induction K using Finset.induction_on with
    | empty =>
      have he : noSmallOpenBond W (∅ : Finset (Fin n)) (t^2)=Set.univ := by ext A; simp [noSmallOpenBond]
      simp [he]
    | insert e K he ih =>
      let U := noSmallOpenBond W K (t^2)
      let V := {A : BandMatrix W (n+1) | openBondSquareProfile A e≤t^2}
      let S := U∩V
      have hU : IsOpenBondEvent U := noSmallOpenBond_isEvent W K (t^2)
      have hS : IsOpenBondEvent S := hU.inter (isOpenBondEvent_le W e (t^2))
      have hEq : (noSmallOpenBond W (insert e K) (t^2))ᶜ=Uᶜ∪S := by
        ext A
        have hA : A∈noSmallOpenBond W (insert e K) (t^2) ↔
            t^2<openBondSquareProfile A e ∧ A∈U := by
          constructor
          · intro h
            exact ⟨h e (Finset.mem_insert_self ..),fun f hf ↦ h f (Finset.mem_insert_of_mem hf)⟩
          · rintro ⟨h₁,h₂⟩ f hf
            rcases Finset.mem_insert.mp hf with rfl | hf
            · exact h₁
            · exact h₂ f hf
        change (A∉noSmallOpenBond W (insert e K) (t^2)) ↔ (A∉U ∨ A∈U∧openBondSquareProfile A e≤t^2)
        rw [hA]
        by_cases h : A∈U <;> simp [h,not_lt]
      have hDis : Disjoint Uᶜ S := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁ h₂.1
      have hOld := ih (fun f hf ↦ hK f (Finset.mem_insert_of_mem hf))
      obtain ⟨hp,hq⟩ := hK e (Finset.mem_insert_self ..)
      let p := e.val
      let q := n-(e.val+1)
      have hPQ : (p+1)+(q+1)=n+1 := by unfold p q; omega
      have hQ : 0<q := by unfold q; omega
      have hCut := openBondEvent_endpointLog_le_at_smallBond hW z S hS hp hQ hPQ j ht
        (fun A hA ↦ hA.2)
      have hNew : (∫ A in S, F A ∂μ)≤L*μ.real S :=
        hCut.trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) ENNReal.toReal_nonneg)
      rw [hEq,setIntegral_union hDis hS.1 hI.integrableOn hI.integrableOn,measureReal_union hDis hS.1,mul_add]
      exact add_le_add hOld hNew
  have hT : IsOpenBondEvent T := noSmallOpenBond_isEvent W J (t^2)
  have hFail := (openBondEvent_endpointLog_le hW hn z T hT j).2
  have hFail' : (∫ A in T, F A ∂μ)≤C*μ.real T :=
    hFail.trans (mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg)
  have hHit : (∫ A in Tᶜ, F A ∂μ)≤L*μ.real Tᶜ := hSuccess J hJ
  have hu : μ.real Tᶜ=1-μ.real T := by
    rw [measureReal_compl hT.1]
    simp [Measure.real]
  rw [← integral_add_compl hT.1 hI]
  rw [hu] at hHit
  exact (add_le_add hFail' hHit).trans_eq (add_comm ..)

theorem exists_openEndpointLog_mean_le (hW : 0<W) (D : ℝ) (hD : 0≤D) :
    ∃ n : ℕ, 3≤n ∧ ∀ z : ℂ,
      (∫ A, openEndpointLog z A ∂openMatrixLaw W (n+1))≤ -D := by
  let j : Fin W := ⟨0,hW⟩
  let C := max 0 (openBondEventBlockLogBound j)
  have hC : 0≤C := le_max_left ..
  let t := Real.exp (-(2*C+D+2))
  have ht : 0<t := Real.exp_pos _
  let θ := (openBondSquareLaw W (Set.Ioi (t^2))).toReal
  have hθ₀ : 0≤θ := ENNReal.toReal_nonneg
  have hθ : θ<1 := by
    unfold θ
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr
      (openBondSquareLaw_Ioi_lt_one hW ht)
    simpa only [ENNReal.toReal_one] using h
  have hG : 0<C+D+2 := by linarith
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hT (Iio_mem_nhds (inv_pos.mpr hG)))
  let n := m+3
  let e : Fin (m+1) ↪ Fin n :=
    ⟨fun i ↦ i.succ.castSucc, fun _ _ h ↦ Fin.succ_injective _ (Fin.castSucc_injective _ h)⟩
  let J := Finset.univ.map e
  have hCard : J.card=m+1 := by simp [J]
  have hInt : ∀ k∈J, 0<k.val ∧ k.val+1<n := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    change (0 : ℕ) < i.val + 1 ∧ i.val + 1 + 1 < m + 3
    have := i.isLt
    omega
  refine ⟨n,by unfold n; omega,?_⟩
  intro z
  have h := openEndpointLog_mean_le_noSmall hW (by unfold n; omega) z j J hInt ht
    (le_max_right .. : openBondEventBlockLogBound j≤C)
  dsimp only at h
  have hM : (openMatrixLaw W (n+1)).real (noSmallOpenBond W J (t^2))=θ^(m+1) := by
    rw [Measure.real,measure_noSmallOpenBond,ENNReal.toReal_pow,hCard]
  rw [hM,show Real.log t= -(2*C+D+2) from Real.log_exp _] at h
  have hm' : (C+D+2)*θ^(m+1)≤1 := by
    have hm := hm (m+1) (by omega)
    rw [inv_eq_one_div] at hm
    rw [mul_comm]
    exact ((lt_div_iff₀ hG).mp hm).le
  nlinarith

end NHBandPoisson
