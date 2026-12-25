module

public import NHBandPoisson.CrossoverArcCompanionReferenceIntegral
public import NHBandPoisson.CrossoverArcCompanionPinnedIntegral

/-! The spatial source multiplier of the actual radially integrated pencil.
The positive mass shares recover the pinned log increments exactly. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem logMassIncrements_crossoverArcPhysicalMassShares (b : J→ℝ) (hb : (∑ i,b i)=0) :
    logMassIncrements (Real.log ∘ crossoverArcPhysicalMassShares b)=b := by
  let Z := ∑ i : J,Real.exp (cyclicPrefixValues b i)
  have hZ : 0<Z := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog (i) : Real.log (crossoverArcPhysicalMassShares b i)=cyclicPrefixValues b i-Real.log Z := by
    change Real.log (Real.exp (cyclicPrefixValues b i)/Z)=_
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp]
  funext i
  simp only [logMassIncrements,Function.comp_apply,hlog,sub_sub_sub_cancel_right]
  exact cyclicPrefixValues_difference b hb i

def crossoverArcPhysicalSpatialMultiplier (k : ℕ) (a g : J→ℂ) (t : ℂ) (v : ℝ) (b y : J→ℝ) : ℂ :=
  let R := crossoverArcCompanionRadialMean k a g t y
  let D := crossoverRankOneRegularSiteEdge b y R 0
  let D₁ := crossoverRankOneRegularSiteEdge b y 1 0
  (D.det/D₁.det)*(((∏ i,crossoverArcCompanionRadialMoment k 0 a g t y i)/
      crossoverRankOneOrdinaryRadialProduct k 0 y)*Complex.exp (-(v:ℂ)))

theorem crossoverArcCompanionRadialIntegral_div_referenceProduct_eq_multiplier_mul_readout
    (k : ℕ) (b y : J→ℝ) (a g : J→ℂ) (t : ℂ) (v : ℝ)
    (h₀ : ∀ i,crossoverArcCompanionRadialMoment k 0 a g t y i≠0) :
    let R := crossoverArcCompanionRadialMean k a g t y
    IsUnit (crossoverRankOneRegularSiteEdge b y R 0).det →
    (crossoverArcCompanionRadialJacobian b*(∫ r,crossoverArcCenteredCompanionRadialIntegrand k b y a g t r
      ∂Measure.pi (fun _ : J ↦ ProbabilityTheory.expMeasure (k+1:ℝ))))/
      crossoverArcCenteredCompanionReferenceProduct k b y*Complex.exp (-(v:ℂ))=
      crossoverArcPhysicalSpatialMultiplier k a g t v b y*crossoverArcCenteredCompanionReadout b y a g t R :=
  crossoverArcCompanionRadialIntegral_div_referenceProduct_eq k b y a g t v h₀

theorem exists_norm_crossoverArcPhysicalSpatialMultiplier_sub_occupation_le :
    ∃ η u C K : ℝ, 0<η ∧ 0<u ∧ u<1 ∧ 0<C ∧ 0<K ∧ ∃ N : ℕ,
      ∀ k≥N,∀ l : ℕ,3≤l+1 → ∀ (a : Fin (l+1)→ℂ) (A : Finset (Fin (l+1))) (ε w : ℂ)
        (b y : Fin (l+1)→ℝ) {B ρ : ℝ}, 0≤ρ → ρ≤η → (∑ i,b i)=0 →
      (∀ i,|b i|≤ρ ∧ |y i|≤ρ) → (∀ i,‖a i‖≤B) →
      let L := (l+1:ℝ)
      let W := (k+1:ℝ)
      W*L*‖ε‖^2=1 →
      let g (i : Fin (l+1)) : ℂ := if i∈A then 1 else 0
      let β (i : Fin (l+1)) := ε*a i
      let p := crossoverArcSpatialBlockPinAction (k+1) β (crossoverArcPhysicalMassShares b)
      let G := 2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re
      let q := ((A.card:ℝ)/L)*‖w‖^2
      let v := (‖ε‖*(B+‖w‖))^2
      let h := 2*v+2*u^(k+1)
      let e := (4*ρ/3)*(B+‖w‖)^2+(Real.exp ρ-Real.exp (-ρ))*B^2
      v≤1/2 → K*L*h≤1 → e≤1 →
      let M := crossoverArcPhysicalSpatialMultiplier k β g (ε*w) (p+G) b y
      ‖M-Complex.exp (q:ℂ)‖≤Real.exp q*((1+2*K*L*h)*
        (2*e+Real.exp e*(Real.exp (L*(C*u^(k+1)))-1))+2*K*L*h) := by
  obtain ⟨s,u,C,hs,hu,hu',hC,N,HR⟩ := exists_crossoverArcCompanionRadialMean_regular
  obtain ⟨η,K,hη,hK,HD⟩ := exists_norm_crossoverArcCenteredRadialDetRatio_sub_one_le
  refine ⟨min η (min (s/2) (1/2)),u,C,K,lt_min hη (lt_min (half_pos hs) (by norm_num)),hu,hu',hC,hK,N,?_⟩
  intro k hk l hl a A ε w b y B ρ hρ hcut hb hreg ha L W hε g β p G q v h e hv hsmall he M
  let c (i : Fin (l+1)) := a i+(if i∈A then w else 0)
  let V (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let R := crossoverArcCompanionRadialMean k β g (ε*w) y
  let D := (crossoverRankOneRegularSiteEdge b y R 0).det/(crossoverRankOneRegularSiteEdge b y 1 0).det
  let O := ((∏ i,crossoverArcCompanionRadialMoment k 0 β g (ε*w) y i)/crossoverRankOneOrdinaryRadialProduct k 0 y)*
    Complex.exp (-((p+G:ℝ):ℂ))
  have hsource (i) : β i+(ε*w)*g i=ε*c i := by by_cases hi : i∈A <;> simp [β,g,c,hi,mul_add]
  have hc (i) : ‖c i‖≤B+‖w‖ := by
    by_cases hi : i∈A
    · simpa [c,hi] using (norm_add_le (a i) w).trans (add_le_add (ha i) le_rfl)
    · simpa [c,hi] using (ha i).trans (le_add_of_nonneg_right (norm_nonneg w))
  have hv' (i) : ‖β i+(ε*w)*g i‖^2≤v := by
    rw [hsource,norm_mul]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)) 2
  have hstep (i) := HR k hk l β g (ε*w) y i ((hv' i).trans hv) (by
    have hρs := (hcut.trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [hρs,(hreg ((finRotate (l+1)).symm i)).2,(hreg i).2])
  have hR (i) : ‖R i-1‖≤h := (hstep i).2.2.trans (add_le_add (mul_le_mul_of_nonneg_left (hv' i) (by norm_num)) le_rfl)
  have hd : ‖D-1‖≤2*K*L*h := (HD l hl b y R (by unfold h v; positivity) (fun i ↦
    ⟨(hreg i).1.trans (hcut.trans (min_le_left _ _)),(hreg i).2.trans (hcut.trans (min_le_left _ _))⟩)
      hR hsmall).2.2
  have hVs (i) : V i≠0 ∧ ‖(V i)⁻¹-1‖≤4*ρ/3 := by
    have hρ' := (hcut.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hCof := crossoverArcScalarRegularCoefficient_bounds (fun _ ↦ 1) y (ρ:=0) (θ:=ρ)
      (by simp) (fun i ↦ (hreg i).2) (by linarith) i
    simpa [V,crossoverArcScalarRegularCoefficient] using (show _ ∧ _≤4*ρ/3 from
      ⟨hCof.1,hCof.2.trans (by ring_nf; rfl)⟩)
  have hspos (i) : 0<crossoverArcPhysicalMassShares b i := div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hlog := norm_crossoverArcIntegratedOrdinaryExponent_sub_quadratic_le (k+1) A a ε w (crossoverArcPhysicalMassShares b)
    y hspos (by simpa [W,L] using hε) ha (by rw [logMassIncrements_crossoverArcPhysicalMassShares b hb]; exact fun i ↦ (hreg i).1) (fun i ↦ (hVs i).2)
  have he₀ : 0≤e := add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (sq_nonneg _))
  have ho := norm_crossoverArcIntegratedOrdinaryRatio_sub_exp_le k β g (ε*w) y (p+G) q he₀ he
    (fun i ↦ (hVs i).1) (fun i ↦ (hstep i).2.1) (by
      simp_rw [hsource]; simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,sub_add_eq_sub_sub,Nat.cast_succ,c,p,β,G,q,L,e] using hlog)
  let E := Complex.exp (q:ℂ)
  have hE : ‖E‖=Real.exp q := Complex.norm_exp _
  have hDn : ‖D‖≤1+2*K*L*h := by
    calc
      _ ≤ ‖D-1‖+1 := by simpa using norm_add_le (D-1) 1
      _ ≤ _ := by linarith only [hd]
  change ‖D*O-E‖≤_
  rw [show D*O-E=D*(O-E)+(D-1)*E by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hE]
  refine (add_le_add (mul_le_mul hDn ho (norm_nonneg _) (by unfold h v; positivity))
    (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))).trans_eq ?_
  ring

end NHBandPoisson
