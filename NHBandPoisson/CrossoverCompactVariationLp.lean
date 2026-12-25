module

public import NHBandPoisson.CrossoverCompactCausalVariationMoments
public import NHBandPoisson.GinibreAngularLocalJacobianBounds
public import NHBandPoisson.GinibreAngularMixedCubicLp

/-! Moment estimates for the commutator and the first variation of the
compact mixed cubic. Two linear filter outputs use fourth moments and
the quadratic inverse correction uses second moments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 3000000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem holderTriple_num {a b c : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a⁻¹+b⁻¹=c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos ha,← ENNReal.ofReal_inv_of_pos hb,← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_add (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le),h]

private local instance : ENNReal.HolderTriple 4 4 2 := by
  simpa using holderTriple_num (a:=4) (b:=4) (c:=2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private local instance : ENNReal.HolderTriple 2 2 1 := by
  simpa using holderTriple_num (a:=2) (b:=2) (c:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem eLpNorm_of_norm_le_mul {f g h : Ω→M} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) (hBound : ∀ x,‖h x‖≤‖f x‖*‖g x‖) :
    eLpNorm h r μ≤eLpNorm f p μ*eLpNorm g q μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p:=p) (q:=q) (r:=r) hf.norm hg.norm
  change eLpNorm (fun x ↦ ‖f x‖*‖g x‖) r μ≤_ at h
  rw [eLpNorm_norm _ hf,eLpNorm_norm _ hg] at h
  exact (eLpNorm_mono_real (p:=r) hh hBound).trans h

theorem memLp_and_eLpNorm_crossoverCompactBCH_le
    {f g : Ω→M} {B D : ℝ} (hB : 0≤B)
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hfn : eLpNorm f 4 μ≤ENNReal.ofReal B) (hgn : eLpNorm g 4 μ≤ENNReal.ofReal D) :
    let C (x : Ω) := ginibreAngularBCHCommutator (f x) (g x)
    MemLp C 2 μ ∧ eLpNorm C 2 μ≤ENNReal.ofReal (B*D) := by
  intro C
  have h : Continuous (Function.uncurry (ginibreAngularBCHCommutator (k:=k))) := by
    unfold Function.uncurry ginibreAngularBCHCommutator
    fun_prop
  have hC : AEStronglyMeasurable C μ :=
    h.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hBound : eLpNorm C 2 μ≤ENNReal.ofReal (B*D) := by
    rw [ENNReal.ofReal_mul hB]
    exact (eLpNorm_of_norm_le_mul hf.aestronglyMeasurable hg.aestronglyMeasurable hC
      (fun x ↦ norm_ginibreAngularBCHCommutator_le_mul (f x) (g x))).trans (mul_le_mul' hfn hgn)
  exact ⟨hBound.trans_lt ENNReal.ofReal_lt_top,hBound⟩

theorem memLp_and_eLpNorm_crossoverCompactBCH_sub_le
    {f g u v : Ω→M} {B D : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) (hu : MemLp u 4 μ) (hv : MemLp v 4 μ)
    (hgn : eLpNorm g 4 μ≤ENNReal.ofReal B) (hun : eLpNorm u 4 μ≤ENNReal.ofReal B)
    (hfu : eLpNorm (f-u) 4 μ≤ENNReal.ofReal D) (hgv : eLpNorm (g-v) 4 μ≤ENNReal.ofReal D) :
    let C (x : Ω) := ginibreAngularBCHCommutator (f x) (g x)-ginibreAngularBCHCommutator (u x) (v x)
    MemLp C 2 μ ∧ eLpNorm C 2 μ≤ENNReal.ofReal (2*B*D) := by
  intro C
  let A (x : Ω) := ginibreAngularBCHCommutator ((f-u) x) (g x)
  let Q (x : Ω) := ginibreAngularBCHCommutator (u x) ((g-v) x)
  have hEq : C=A+Q := by
    funext x
    simp only [C,A,Q,Pi.add_apply,Pi.sub_apply,ginibreAngularBCHCommutator,← smul_sub,← smul_add]
    congr 1
    noncomm_ring
  have hA := memLp_and_eLpNorm_crossoverCompactBCH_le hD (hf.sub hu) hg hfu hgn
  have hQ := memLp_and_eLpNorm_crossoverCompactBCH_le hB hu (hg.sub hv) hun hgv
  have hA₀ : AEStronglyMeasurable A μ := hA.1.aestronglyMeasurable
  have hQ₀ : AEStronglyMeasurable Q μ := hQ.1.aestronglyMeasurable
  rw [hEq]
  have hNorm : eLpNorm (A+Q) 2 μ≤ENNReal.ofReal (2*B*D) := by
    refine (eLpNorm_mono_real (p:=2) (hA₀.add hQ₀) (fun x ↦ norm_add_le (A x) (Q x))).trans ?_
    refine (eLpNorm_norm_add_norm_le (by norm_num) hA₀ hQ₀).trans
      ((add_le_add hA.2 hQ.2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hD hB) (mul_nonneg hB hD)]
    congr 1
    ring
  exact ⟨hNorm.trans_lt ENNReal.ofReal_lt_top,hNorm⟩

private theorem eLpNorm_matrixMul_le {f g : Ω→M} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f*g) r μ≤eLpNorm f p μ*eLpNorm g q μ := by
  exact eLpNorm_of_norm_le_mul hf hg (hf.mul hg) (fun x ↦ norm_mul_le (f x) (g x))

theorem memLp_and_eLpNorm_crossoverCompactTraceProduct_le
    {f g h : Ω→M} {A B C : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hf : MemLp f 2 μ) (hg : MemLp g 4 μ) (hh : MemLp h 4 μ)
    (hfn : eLpNorm f 2 μ≤ENNReal.ofReal A) (hgn : eLpNorm g 4 μ≤ENNReal.ofReal B)
    (hhn : eLpNorm h 4 μ≤ENNReal.ofReal C) :
    let T (x : Ω) := (f x*(g x*h x)).trace
    MemLp T 1 μ ∧ eLpNorm T 1 μ≤ENNReal.ofReal ((k:ℝ)*A*B*C) := by
  intro T
  let F := f*(g*h)
  have hf₀ := hf.aestronglyMeasurable
  have hg₀ := hg.aestronglyMeasurable
  have hh₀ := hh.aestronglyMeasurable
  have hF : AEStronglyMeasurable F μ := hf₀.mul (hg₀.mul hh₀)
  have hT : AEStronglyMeasurable T μ := continuous_id.matrix_trace.comp_aestronglyMeasurable hF
  have hTrace (x : Ω) : ‖T x‖≤(k:ℝ)*‖F x‖ := by
    exact norm_trace_le_card_mul_ginibreMatrixOperatorNorm (F x)
  have hNorm := eLpNorm_mono_real (p:=1) hT hTrace
  change eLpNorm T 1 μ≤eLpNorm ((k:ℝ) • (fun x ↦ ‖F x‖)) 1 μ at hNorm
  rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_natCast,eLpNorm_norm _ hF] at hNorm
  have hBound : eLpNorm T 1 μ≤ENNReal.ofReal ((k:ℝ)*A*B*C) := by
    have hF₁ := (eLpNorm_matrixMul_le (p:=2) (q:=2) (r:=1) hf₀ (hg₀.mul hh₀)).trans
      (mul_le_mul' hfn ((eLpNorm_matrixMul_le (p:=4) (q:=4) (r:=2) hg₀ hh₀).trans
        (mul_le_mul' hgn hhn)))
    refine hNorm.trans ((mul_le_mul' le_rfl hF₁).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hB,← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    congr 1
    ring
  exact ⟨hBound.trans_lt ENNReal.ofReal_lt_top,hBound⟩

private theorem memLp_and_eLpNorm_traceProduct_sub_le {f g h a b c : Ω→M}
    {A B D E : ℝ} (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hE : 0≤E)
    (hf : MemLp f 2 μ) (hg : MemLp g 4 μ) (hh : MemLp h 4 μ)
    (ha : MemLp a 2 μ) (hb : MemLp b 4 μ) (hc : MemLp c 4 μ)
    (han : eLpNorm a 2 μ≤ENNReal.ofReal A) (hgn : eLpNorm g 4 μ≤ENNReal.ofReal B)
    (hhn : eLpNorm h 4 μ≤ENNReal.ofReal B) (hbn : eLpNorm b 4 μ≤ENNReal.ofReal B)
    (hfa : eLpNorm (f-a) 2 μ≤ENNReal.ofReal E) (hgb : eLpNorm (g-b) 4 μ≤ENNReal.ofReal D)
    (hhc : eLpNorm (h-c) 4 μ≤ENNReal.ofReal D) :
    let Δ (x : Ω) := (f x*(g x*h x)).trace-(a x*(b x*c x)).trace
    MemLp Δ 1 μ ∧ eLpNorm Δ 1 μ≤ENNReal.ofReal ((k:ℝ)*(E*B^2+2*A*B*D)) := by
  intro Δ
  let X (x : Ω) := ((f-a) x*(g x*h x)).trace
  let Y (x : Ω) := (a x*((g-b) x*h x)).trace
  let Z (x : Ω) := (a x*(b x*(h-c) x)).trace
  have hx := memLp_and_eLpNorm_crossoverCompactTraceProduct_le hE hB
    (hf.sub ha) hg hh hfa hgn hhn
  have hy := memLp_and_eLpNorm_crossoverCompactTraceProduct_le hA hD
    ha (hg.sub hb) hh han hgb hhn
  have hz := memLp_and_eLpNorm_crossoverCompactTraceProduct_le hA hB
    ha hb (hh.sub hc) han hbn hhc
  have hEqual : Δ=X+Y+Z := by
    funext x
    simp only [Δ,X,Y,Z,Pi.sub_apply,Pi.add_apply,sub_mul,mul_sub,Matrix.trace_sub]
    abel
  have hSum := (eLpNorm_add_le (f:=X+Y) (g:=Z) (μ:=μ) (le_refl (1:ℝ≥0∞))).trans
    (add_le_add ((eLpNorm_add_le (f:=X) (g:=Y) (μ:=μ) (le_refl (1:ℝ≥0∞))).trans
      (add_le_add hx.2 hy.2)) hz.2)
  rw [hEqual]
  refine ⟨(hx.1.add hy.1).add hz.1,hSum.trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem memLp_and_eLpNorm_crossoverCompactVariation_sub_le
    {X Y U V A B C D : Ω→M} {a b d e : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) (he : 0≤e)
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ) (hU : MemLp U 4 μ) (hV : MemLp V 4 μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hC : MemLp C 2 μ) (hD : MemLp D 2 μ)
    (hCn : eLpNorm C 2 μ≤ENNReal.ofReal a) (hDn : eLpNorm D 2 μ≤ENNReal.ofReal a)
    (hXn : eLpNorm X 4 μ≤ENNReal.ofReal b) (hYn : eLpNorm Y 4 μ≤ENNReal.ofReal b)
    (hUn : eLpNorm U 4 μ≤ENNReal.ofReal b) (hVn : eLpNorm V 4 μ≤ENNReal.ofReal b)
    (hXU : eLpNorm (X-U) 4 μ≤ENNReal.ofReal d) (hYV : eLpNorm (Y-V) 4 μ≤ENNReal.ofReal d)
    (hAC : eLpNorm (A-C) 2 μ≤ENNReal.ofReal e) (hBD : eLpNorm (B-D) 2 μ≤ENNReal.ofReal e) :
    let Δ (x : Ω) := crossoverAngularMixedCubicVariation (X x) (Y x) (A x) (B x) -
      crossoverAngularMixedCubicVariation (U x) (V x) (C x) (D x)
    MemLp Δ 1 μ ∧ eLpNorm Δ 1 μ≤ENNReal.ofReal (6*(k:ℝ)*(e*b^2+2*a*b*d)) := by
  intro Δ
  let H (F G K P Q R : Ω→M) (x : Ω) := (F x*(G x*K x)).trace-(P x*(Q x*R x)).trace
  let c₀ := (k:ℝ)*(e*b^2+2*a*b*d)
  have h₁ : MemLp (H A Y Y C V V) 1 μ ∧ eLpNorm (H A Y Y C V V) 1 μ≤ENNReal.ofReal c₀ :=
    memLp_and_eLpNorm_traceProduct_sub_le ha hb hd he hA hY hY hC hV hV hCn hYn hYn hVn hAC hYV hYV
  have h₂ : MemLp (H B Y X D V U) 1 μ ∧ eLpNorm (H B Y X D V U) 1 μ≤ENNReal.ofReal c₀ :=
    memLp_and_eLpNorm_traceProduct_sub_le ha hb hd he hB hY hX hD hV hU hDn hYn hXn hVn hBD hYV hXU
  have h₃ : MemLp (H B X Y D U V) 1 μ ∧ eLpNorm (H B X Y D U V) 1 μ≤ENNReal.ofReal c₀ :=
    memLp_and_eLpNorm_traceProduct_sub_le ha hb hd he hB hX hY hD hU hV hDn hXn hYn hUn hBD hXU hYV
  have h₄ : MemLp (H A Y X C V U) 1 μ ∧ eLpNorm (H A Y X C V U) 1 μ≤ENNReal.ofReal c₀ :=
    memLp_and_eLpNorm_traceProduct_sub_le ha hb hd he hA hY hX hC hV hU hCn hYn hXn hVn hAC hYV hXU
  have h₅ : MemLp (H A X Y C U V) 1 μ ∧ eLpNorm (H A X Y C U V) 1 μ≤ENNReal.ofReal c₀ :=
    memLp_and_eLpNorm_traceProduct_sub_le ha hb hd he hA hX hY hC hU hV hCn hXn hYn hUn hAC hXU hYV
  have h₆ : MemLp (H B X X D U U) 1 μ ∧ eLpNorm (H B X X D U U) 1 μ≤ENNReal.ofReal c₀ :=
    memLp_and_eLpNorm_traceProduct_sub_le ha hb hd he hB hX hX hD hU hU hDn hXn hXn hUn hBD hXU hXU
  have hEqual : Δ=H A Y Y C V V+H B Y X D V U+H B X Y D U V-
      H A Y X C V U-H A X Y C U V-H B X X D U U := by
    funext x
    simp only [Δ,H,crossoverAngularMixedCubicVariation,pow_two,Pi.add_apply,Pi.sub_apply,
      Matrix.mul_add,Matrix.trace_add]
    abel
  have hAdd {f g : Ω→ℂ} {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
      (hf : eLpNorm f 1 μ≤ENNReal.ofReal u) (hg : eLpNorm g 1 μ≤ENNReal.ofReal v) :
      eLpNorm (f+g) 1 μ≤ENNReal.ofReal (u+v) := by
    rw [ENNReal.ofReal_add hu hv]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add hf hg)
  have hSub {f g : Ω→ℂ} {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
      (hf : eLpNorm f 1 μ≤ENNReal.ofReal u) (hg : eLpNorm g 1 μ≤ENNReal.ofReal v) :
      eLpNorm (f-g) 1 μ≤ENNReal.ofReal (u+v) := by
    rw [ENNReal.ofReal_add hu hv]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add hf hg)
  have hP : 0≤c₀ := by dsimp only [c₀]; positivity
  have hSum := hSub (by positivity) hP (hSub (by positivity) hP (hSub (by positivity) hP
    (hAdd (by positivity) hP (hAdd hP hP h₁.2 h₂.2) h₃.2) h₄.2) h₅.2) h₆.2
  rw [hEqual]
  refine ⟨(((((h₁.1.add h₂.1).add h₃.1).sub h₄.1).sub h₅.1).sub h₆.1),hSum.trans_eq ?_⟩
  congr 1
  dsimp only [c₀]
  ring

end NHBandPoisson
