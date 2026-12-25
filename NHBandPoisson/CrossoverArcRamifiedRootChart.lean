module

public import NHBandPoisson.CrossoverArcRamifiedTraceBound
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A parametrized simple-root branch has the required power bounds
when the source velocity has at most the usual ramification pole. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 1300000 in
theorem crossoverArc_ramified_root_derivatives_le
    {u w a b : ℂ→ℂ} {s₀ t du dw da db : ℂ} {m : ℕ} (hm : 2≤m) (ht : t≠0)
    (ht₁ : ‖t‖≤1) {C : ℝ} (hC : 0≤C)
    (hu : HasDerivAt u du (s₀+t^m)) (hw : HasDerivAt w dw (s₀+t^m))
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hU : (fun z ↦ u (s₀+z^m)) =ᶠ[𝓝 t] a)
    (hW : (fun z ↦ w (s₀+z^m)*z^(m-1)) =ᶠ[𝓝 t] b)
    (hA : ‖da‖≤C) (hB : ‖b t‖≤C) (hB' : ‖db‖≤C) :
    ‖w (s₀+t^m)‖≤C/‖t‖^(m-1) ∧ ‖du‖≤C/‖t‖^(m-1) ∧
      ‖dw‖≤C/‖t‖^(2*m-1) := by
  let x := ‖t‖
  let W := w (s₀+t^m)
  let A := x^(m-1)
  let B := x^(m-2)
  let M := (m:ℝ)
  have hx : 0<x := norm_pos_iff.mpr ht
  have hM₁ : 1≤M := by unfold M; exact_mod_cast (show 1≤m by omega)
  have hM : 0<M := zero_lt_one.trans_le hM₁
  have hA₀ : 0<A := pow_pos hx _
  have hB₀ : 0<B := pow_pos hx _
  have hAB : A=B*x := by
    unfold A B
    rw [← pow_succ,show m-2+1=m-1 by omega]
  have hSc : HasDerivAt (fun z : ℂ ↦ s₀+z^m) ((m:ℂ)*t^(m-1)) t :=
    (hasDerivAt_pow m t).const_add s₀
  have hDU : da=du*((m:ℂ)*t^(m-1)) :=
    ha.unique ((hu.comp t hSc).congr_of_eventuallyEq hU.symm)
  have hW' : ∀ᶠ z in 𝓝 t, b z=w (s₀+z^m)*z^(m-1) := hW.symm
  have hDW : db=dw*((m:ℂ)*t^(m-1))*t^(m-1)+W*(((m-1:ℕ):ℂ)*t^(m-2)) := by
    have h := (hw.comp t hSc).fun_mul (hasDerivAt_pow (m-1) t)
    simp only [Function.comp_def,show m-1-1=m-2 by omega] at h
    exact hb.unique (h.congr_of_eventuallyEq hW')
  have hW₀ : ‖W‖≤C/A := by
    apply (le_div_iff₀ hA₀).mpr
    have h := congrArg norm hW.self_of_nhds
    change ‖W*t^(m-1)‖=‖b t‖ at h
    rw [norm_mul,norm_pow] at h
    exact h.le.trans hB
  have hDu : ‖du‖≤C/A := by
    apply (le_div_iff₀ hA₀).mpr
    have h := congrArg norm hDU
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow] at h
    have hBound : ‖du‖*(M*A)≤C := h.ge.trans hA
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr hM₁) hA₀.le])
      (norm_nonneg du)).trans hBound
  have hLead : dw*((m:ℂ)*t^(m-1))*t^(m-1)=db-W*(((m-1:ℕ):ℂ)*t^(m-2)) := by
    rw [hDW,add_sub_cancel_right]
  have hLeadNorm := congrArg norm hLead
  simp only [norm_mul,norm_pow,Complex.norm_natCast] at hLeadNorm
  have hTail : ‖W*(((m-1:ℕ):ℂ)*t^(m-2))‖≤C*(M-1)/x := by
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Nat.cast_sub (by omega : 1≤m),Nat.cast_one]
    calc
      _ ≤ (C/A)*((M-1)*B) := mul_le_mul_of_nonneg_right hW₀
        (mul_nonneg (sub_nonneg.mpr hM₁) hB₀.le)
      _ = _ := by rw [hAB]; field_simp [hB₀.ne',hx.ne'] <;> ring
  have hDw : ‖dw‖*(M*A)*A≤C*M/x := by
    calc
      _ = ‖db-W*(((m-1:ℕ):ℂ)*t^(m-2))‖ := hLeadNorm
      _ ≤ C+C*(M-1)/x := (norm_sub_le _ _).trans (add_le_add hB' hTail)
      _ ≤ C/x+C*(M-1)/x := add_le_add
        ((le_div_iff₀ hx).mpr (mul_le_of_le_one_right hC ht₁)) le_rfl
      _ = _ := by ring
  have hPow : A*A*x=x^(2*m-1) := by
    unfold A
    rw [← pow_add,← pow_succ,show m-1+(m-1)+1=2*m-1 by omega]
  have hMult := mul_le_mul_of_nonneg_right hDw hx.le
  have hLeft : (‖dw‖*(M*A)*A)*x=M*(‖dw‖*x^(2*m-1)) := by
    rw [← hPow]
    ring
  rw [hLeft,div_mul_cancel₀ _ hx.ne',mul_comm C M] at hMult
  have hFinal := le_of_mul_le_mul_left hMult hM
  exact ⟨hW₀,hDu,(le_div_iff₀ (pow_pos hx _)).mpr hFinal⟩

end NHBandPoisson
