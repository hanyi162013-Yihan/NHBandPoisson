module

public import NHBandPoisson.GinibreFiniteProductDensity
public import NHBandPoisson.GinibreCyclicAngularTransfer
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! The ordered product constraint reduces the bridge tail to a convolution kernel. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {G : Type*} [Group G]

def ginibreOrderedFinProduct {n : ℕ} (x : Fin n → G) : G :=
  (List.ofFn x).prod

@[simp] theorem ginibreOrderedFinProduct_zero (x : Fin 0 → G) :
    ginibreOrderedFinProduct x=1 := by
  simp [ginibreOrderedFinProduct]

theorem ginibreOrderedFinProduct_succ {n : ℕ} (x : Fin (n+1) → G) :
    ginibreOrderedFinProduct x=x 0*ginibreOrderedFinProduct (fun i : Fin n ↦ x i.succ) := by
  rw [ginibreOrderedFinProduct,List.ofFn_succ,List.prod_cons]
  rfl

theorem ginibreOrderedFinProduct_append {m n : ℕ} (x : Fin m → G) (y : Fin n → G) :
    ginibreOrderedFinProduct (Fin.append x y)=ginibreOrderedFinProduct x*ginibreOrderedFinProduct y := by
  rw [ginibreOrderedFinProduct,List.ofFn_fin_append,List.prod_append]
  rfl

variable [MeasurableSpace G] [MeasurableMul₂ G]

theorem measurable_ginibreOrderedFinProduct (n : ℕ) :
    Measurable (@ginibreOrderedFinProduct G _ n) := by
  induction n with
  | zero =>
    rw [show (ginibreOrderedFinProduct : (Fin 0 → G) → G)=fun _ ↦ 1 from
      funext ginibreOrderedFinProduct_zero]
    exact measurable_const
  | succ n ih =>
    have h : (ginibreOrderedFinProduct : (Fin (n+1) → G) → G)=
        fun x ↦ x 0*ginibreOrderedFinProduct (fun i : Fin n ↦ x i.succ) := by
      funext x
      exact ginibreOrderedFinProduct_succ x
    rw [h]
    exact (measurable_pi_apply 0).mul (ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))

variable [MeasurableInv G]

def ginibreKernelConvolutionSemigroup (μ : Measure G) (p : ℝ → G → ℝ≥0∞) : Prop :=
  ∀ s t : ℝ, 0<s → 0<t → ∀ a : G,
    (∫⁻ x, p s x*p t (x⁻¹*a) ∂μ)=p (s+t) a

def ginibreBridgeTailWeight {n : ℕ} (p : ℝ → G → ℝ≥0∞) (s t : ℝ) (a : G)
    (x : Fin n → G) : ℝ≥0∞ :=
  (∏ i, p s (x i))*p t ((a*ginibreOrderedFinProduct x)⁻¹)

theorem measurable_ginibreBridgeTailWeight {n : ℕ} {p : ℝ → G → ℝ≥0∞} {s t : ℝ}
    (hs : Measurable (p s)) (ht : Measurable (p t)) :
    Measurable (fun z : G × (Fin n → G) ↦ ginibreBridgeTailWeight p s t z.1 z.2) := by
  unfold ginibreBridgeTailWeight
  exact (Finset.measurable_prod _ fun i _ ↦ hs.comp ((measurable_pi_apply i).comp measurable_snd)).mul
    (ht.comp ((measurable_fst.mul ((measurable_ginibreOrderedFinProduct n).comp measurable_snd)).inv))

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_ginibreBridgeTailWeight
    (μ : Measure G) [SigmaFinite μ] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {s : ℝ} (hs : 0<s) (n : ℕ) (a : G) {t : ℝ} (ht : 0<t) :
    (∫⁻ x : Fin n → G, ginibreBridgeTailWeight p s t a x
      ∂Measure.pi (fun _ : Fin n ↦ μ)) = p (t+(n:ℝ)*s) a⁻¹ := by
  induction n generalizing a with
  | zero => simp [ginibreBridgeTailWeight,Measure.pi_empty_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ G) 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    let h (z : G × (Fin n → G)) := p s z.1 * ginibreBridgeTailWeight p s t (a*z.1) z.2
    have hh : Measurable h :=
      ((hMeas s).comp measurable_fst).mul
        ((measurable_ginibreBridgeTailWeight (n:=n) (hMeas s) (hMeas t)).comp
          ((measurable_const.mul measurable_fst).prodMk measurable_snd))
    calc
      _ = ∫⁻ z, h z ∂μ.prod ν := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        apply lintegral_congr
        intro z
        simp [h,ginibreBridgeTailWeight,Fin.prod_univ_succ,ginibreOrderedFinProduct_succ,
          MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,mul_assoc]
      _ = ∫⁻ x, p s x * p (t+(n:ℝ)*s) ((a*x)⁻¹) ∂μ := by
        rw [lintegral_prod _ hh.aemeasurable]
        apply lintegral_congr
        intro x
        have hm : Measurable (ginibreBridgeTailWeight p s t (a*x) : (Fin n → G) → ℝ≥0∞) :=
          (measurable_ginibreBridgeTailWeight (n:=n) (hMeas s) (hMeas t)).comp
            (measurable_const.prodMk measurable_id)
        change (∫⁻ y, p s x * ginibreBridgeTailWeight p s t (a*x) y ∂ν) = _
        rw [lintegral_const_mul _ hm,ih (a*x)]
      _ = _ := by
        have ht' : 0<t+(n:ℝ)*s := by positivity
        simp_rw [mul_inv_rev]
        rw [hSG s (t+(n:ℝ)*s) hs ht' a⁻¹]
        have hTime : s+(t+(n:ℝ)*s)=t+(↑(n+1):ℝ)*s := by push_cast; ring
        rw [hTime]

def ginibreClosedBridgeWeight {n : ℕ} (p : ℝ → G → ℝ≥0∞) (τ : ℝ)
    (x : Fin n → G) : ℝ≥0∞ :=
  ginibreBridgeTailWeight p τ τ 1 x

theorem lintegral_ginibreClosedBridgeWeight
    (μ : Measure G) [SigmaFinite μ] (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    (∫⁻ x : Fin n → G, ginibreClosedBridgeWeight p τ x
      ∂Measure.pi (fun _ : Fin n ↦ μ)) = p ((n+1:ℝ)*τ) 1 := by
  unfold ginibreClosedBridgeWeight
  rw [lintegral_ginibreBridgeTailWeight μ p hMeas hSG hτ n 1 hτ,inv_one]
  congr 2
  ring

end NHBandPoisson
