module

public import NHBandPoisson.CrossoverRankOneRadialChart
public import NHBandPoisson.CrossoverRankOneAngularPenalty
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! On a fixed small angular chart the scalar ordinary weight
has a uniformly exponentially small relative error. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

private theorem monotoneOn_crossover_exp_rate :
    MonotoneOn (fun q : ℝ ↦ q*Real.exp (1-q)) (Icc 0 1) := by
  let f (q : ℝ) := q*Real.exp (1-q)
  have hD (q : ℝ) : HasDerivAt f (Real.exp (1-q)*(1-q)) q := by
    have h := (hasDerivAt_id q).mul
      ((Real.hasDerivAt_exp (1-q)).comp q ((hasDerivAt_const q (c:=1)).sub (hasDerivAt_id q)))
    convert h using 1
    · rfl
    · simp only [id_eq,Function.comp_apply]
      ring
  have hM : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun q _ ↦ (hD q).continuousAt.continuousWithinAt
    · exact fun q _ ↦ (hD q).differentiableAt.differentiableWithinAt
    · intro q hq
      rw [(hD q).deriv]
      exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (interior_subset hq).2)
  exact hM

theorem exists_crossoverRankOne_regularAngularChart {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ η d r : ℝ, 0<η ∧ 0≤d ∧ d<1 ∧ 0<r ∧ r<1 ∧
      ∀ {q : ℝ} {T : ℂ}, 0≤q → q≤q₀ → ‖T-1‖≤η →
        T≠0 ∧ ‖(q:ℂ)/T‖≤d ∧ ‖(q:ℂ)/T‖*Real.exp (1-((q:ℂ)/T).re)≤r := by
  let Q := Icc (0:ℝ) q₀
  let U := Metric.closedBall (1:ℂ) (1/2)
  let K := Q×ˢU
  let f (x : ℝ × ℂ) := (x.1:ℂ)/x.2
  let a (x : ℝ × ℂ) := ‖f x‖
  let b (x : ℝ × ℂ) := a x*Real.exp (1-(f x).re)
  have hU (T : ℂ) (hT : T∈U) : T≠0 := by
    rintro rfl
    norm_num [U,Metric.mem_closedBall,dist_eq_norm] at hT
  have hf : ContinuousOn f K :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.div continuous_snd.continuousOn
      (fun x hx ↦ hU x.2 hx.2)
  have ha : ContinuousOn a K := hf.norm
  have hB : ContinuousOn b K := ha.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub (Complex.continuous_re.comp_continuousOn hf)))
  have hCompact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let b₀ := q₀*Real.exp (1-q₀)
  have hb₀ : 0≤b₀ := mul_nonneg hq₀ (Real.exp_nonneg _)
  have hb₁ : b₀<1 := by
    rcases hq₀.eq_or_lt with h | h
    · simp [b₀,← h]
    · unfold b₀
      calc
        _=Real.exp (Real.log q₀+1-q₀) := by rw [show Real.log q₀+1-q₀=Real.log q₀+(1-q₀) by ring,
          Real.exp_add,Real.exp_log h]
        _<Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [Real.log_lt_sub_one_of_pos h hq₁.ne])
        _=1 := Real.exp_zero
  let d := (1+q₀)/2
  let r := (1+b₀)/2
  have hD : 0<d-q₀ := by unfold d; linarith
  have hR : 0<r-b₀ := by unfold r; linarith
  obtain ⟨e₁,he₁,H₁⟩ := Metric.uniformContinuousOn_iff.mp (hCompact.uniformContinuousOn_of_continuous ha)
    (d-q₀) hD
  obtain ⟨e₂,he₂,H₂⟩ := Metric.uniformContinuousOn_iff.mp (hCompact.uniformContinuousOn_of_continuous hB)
    (r-b₀) hR
  let η := min (1/2) (min (e₁/2) (e₂/2))
  refine ⟨η,d,r,lt_min (by norm_num) (lt_min (half_pos he₁) (half_pos he₂)),
    by unfold d; positivity,by unfold d; linarith,by unfold r; positivity,by unfold r; linarith,?_⟩
  intro q T hq hq' hT
  have hT₁ : T∈U := by change dist T 1≤1/2; rw [dist_eq_norm]; exact hT.trans (min_le_left _ _)
  have ho : (1:ℂ)∈U := by simp [U]
  have hK₁ : (q,T)∈K := ⟨⟨hq,hq'⟩,hT₁⟩
  have hK₂ : (q,(1:ℂ))∈K := ⟨⟨hq,hq'⟩,ho⟩
  have he : dist ((q,T):ℝ × ℂ) (q,1)=‖T-1‖ := by simp [dist_eq_norm]
  have h₁ := H₁ _ hK₁ _ hK₂ (by rw [he]; exact (hT.trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (by linarith only [he₁]))
  have h₂ := H₂ _ hK₁ _ hK₂ (by rw [he]; exact (hT.trans ((min_le_right _ _).trans
    (min_le_right _ _))).trans_lt (by linarith only [he₂]))
  have ha₀ : a (q,(1:ℂ))=q := by simpa [a,f] using hq
  have hbq : b (q,(1:ℂ))≤b₀ := by
    unfold b b₀
    rw [ha₀]
    simp only [f,div_one,Complex.ofReal_re]
    exact monotoneOn_crossover_exp_rate ⟨hq,hq'.trans hq₁.le⟩ ⟨hq₀,hq₁.le⟩ hq'
  refine ⟨hU T hT₁,?_⟩
  have hA := (le_abs_self (a (q,T)-a (q,1))).trans_lt (by simpa only [Real.dist_eq] using h₁)
  have hB' := (le_abs_self (b (q,T)-b (q,1))).trans_lt (by simpa only [Real.dist_eq] using h₂)
  change a (q,T)≤d ∧ b (q,T)≤r
  exact ⟨by linarith only [hA,ha₀,hq'],by linarith only [hB',hbq]⟩

theorem crossoverRankOneRadialMoment_zero_relative (n : ℕ) (q T : ℂ) (hT : T≠0)
    {d r : ℝ} (hd : 0≤d) (hd' : d<1) (hq : ‖q/T‖≤d)
    (hr : ‖q/T‖*Real.exp (1-(q/T).re)≤r) :
    let W := (n+1:ℝ)
    let z := (W:ℂ)*q/T
    let K := (n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*Complex.exp z
    ‖crossoverRankOneRadialMoment n 0 W q T/K-1‖≤r^(n+1)/(1-d) := by
  intro W z K
  have hW : 0<W := by unfold W; positivity
  have hWc : (W:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hF : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hZ : z=(W:ℂ)*(q/T) := by unfold z; rw [mul_div_assoc]
  have hNorm : ‖z‖=W*‖q/T‖ := by rw [hZ,norm_mul,Complex.norm_real,Real.norm_of_nonneg hW.le]
  have hRe : z.re=W*(q/T).re := by rw [hZ,Complex.re_ofReal_mul]
  have hNorm' : ‖z‖/W=‖q/T‖ := by rw [hNorm,mul_div_cancel_left₀ _ hW.ne']
  have hRe' : z.re/W=(q/T).re := by rw [hRe,mul_div_cancel_left₀ _ hW.ne']
  have hQ : ‖z‖≤d*W := by rw [hNorm,mul_comm d]; exact mul_le_mul_of_nonneg_left hq hW.le
  have hR : ‖z‖/W*Real.exp (1-z.re/W)≤r := by rwa [hNorm',hRe']
  have h := norm_crossoverTruncatedExp_relative_error n z hd hd' hQ hR
  rw [crossoverRankOneRadialMoment_zero_eq_truncatedExp n hW.ne' q T hT]
  refine h.trans_eq' ?_
  congr 2
  unfold K
  change crossoverTruncatedExp n z/Complex.exp z=
    (n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*crossoverTruncatedExp n z/
      ((n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*Complex.exp z)
  field_simp [Complex.exp_ne_zero z]

theorem crossoverRankOneRadialMoment_one_mean_error (n : ℕ) (q T : ℂ) (hT : T≠0) {r : ℝ}
    (hr : ‖q/T‖*Real.exp (1-(q/T).re)≤r) :
    let W := (n+1:ℝ)
    let z := (W:ℂ)*q/T
    let K := (n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*Complex.exp z
    let M := crossoverRankOneRadialMoment n 0 W q T
    ‖M/K-1‖≤1/2 →
      M≠0 ∧ ‖crossoverRankOneRadialMoment n 1 W q T/M-(1-q/T)‖≤2*r^(n+1) := by
  intro W z K M hClose
  let w := q/T
  have hW : 0<W := by unfold W; positivity
  have hWc : (W:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hF : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hK : K≠0 := by unfold K; exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero hF (pow_ne_zero _ (inv_ne_zero hWc))) (pow_ne_zero _ hT)) (Complex.exp_ne_zero _)
  have hK₀ : 0<‖K‖ := norm_pos_iff.mpr hK
  have hSmall : 1/2≤‖M/K‖ := by
    have h := norm_sub_norm_le (1:ℂ) (M/K)
    rw [norm_one,norm_sub_rev] at h
    linarith only [h,hClose]
  have hM : ‖K‖/2≤‖M‖ := by
    rw [norm_div] at hSmall
    have h := (le_div_iff₀ hK₀).mp hSmall
    linarith only [h]
  have hM₀ : 0<‖M‖ := (half_pos hK₀).trans_le hM
  have hMn : M≠0 := norm_pos_iff.mp hM₀
  have hZW : z=(W:ℂ)*w := mul_div_assoc _ _ _
  have hZre : z.re=W*w.re := by rw [hZW,Complex.re_ofReal_mul]
  have hQ : q=w*T := by unfold w; rw [div_mul_cancel₀ _ hT]
  have hNum : ‖w*q^n‖/‖K‖=(W*‖w‖)^(n+1)/((n+1).factorial:ℝ)/Real.exp z.re := by
    unfold K
    simp only [norm_mul,norm_pow,Complex.norm_natCast,norm_inv,Complex.norm_real,Real.norm_of_nonneg hW.le,
      Complex.norm_exp]
    nth_rw 1 [hQ]
    rw [norm_mul,mul_pow,pow_succ (W*‖w‖),mul_pow,Nat.factorial_succ,Nat.cast_mul,
      show ((n+1:ℕ):ℝ)=W by push_cast; rfl]
    have hFt : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [inv_pow]
    field_simp [norm_ne_zero_iff.mpr hT]
  have hAbs : (W*‖w‖)^(n+1)/((n+1).factorial:ℝ)/Real.exp z.re≤r^(n+1) := by
    have hFac : 0<(W/Real.exp 1)^(n+1) := by positivity
    have hBase : (W/Real.exp 1)^(n+1)≤((n+1).factorial:ℝ) := by
      simpa only [W,Nat.cast_add,Nat.cast_one] using factorial_ge_expBase (n+1)
    calc
      _ ≤ (W*‖w‖)^(n+1)/(W/Real.exp 1)^(n+1)/Real.exp z.re :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hFac hBase) (Real.exp_nonneg _)
      _ = (‖w‖*Real.exp (1-w.re))^(n+1) := by
        rw [← div_pow,mul_pow,← Real.exp_nat_mul,hZre,
          show ((n+1:ℕ):ℝ)*(1-w.re)=W-W*w.re by push_cast; unfold W; ring,Real.exp_sub]
        have hE : Real.exp W=(Real.exp 1)^(n+1) := by rw [← Real.exp_nat_mul,mul_one]; push_cast; rfl
        rw [hE]
        field_simp
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr _
  refine ⟨hMn,?_⟩
  rw [crossoverRankOneRadialMoment_one_eq n q T hT]
  change ‖((1-w)*M+w*q^n)/M-(1-w)‖≤_
  rw [add_div,mul_div_cancel_right₀ _ hMn,add_sub_cancel_left,norm_div]
  calc
    _ ≤ ‖w*q^n‖/(‖K‖/2) := div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hK₀) hM
    _ = 2*(‖w*q^n‖/‖K‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [hNum]) (by norm_num)

theorem norm_crossoverRankOneAngularFactor_sub_one_le (p x : ℝ) :
    ‖crossoverRankOneAngularFactor p x-1‖≤(|p|+|x|)/3 := by
  let a := Complex.exp ((p:ℂ)*Complex.I)-1
  let b := Complex.exp (-(x:ℂ)*Complex.I)-1
  have hA : ‖a‖≤|p| := by
    unfold a
    rw [mul_comm (p:ℂ)]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hB : ‖b‖≤|x| := by
    unfold b
    rw [mul_comm (-(x:ℂ)),← Complex.ofReal_neg,← abs_neg x]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [show crossoverRankOneAngularFactor p x-1=(a+b)/3 by
    unfold crossoverRankOneAngularFactor a b
    ring,norm_div,show ‖(3:ℂ)‖=3 by norm_num]
  exact div_le_div_of_nonneg_right ((norm_add_le a b).trans (add_le_add hA hB)) (by norm_num)

theorem exists_crossoverRankOneRadialMoments_regular
    {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ η r C : ℝ, 0<η ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {q p x : ℝ}, 0≤q → q≤q₀ → |p|+|x|≤η →
        let W := (n+1:ℝ)
        let T := crossoverRankOneAngularFactor p x
        let K := (n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*Complex.exp ((W:ℂ)*(q:ℂ)/T)
        let M := crossoverRankOneRadialMoment n 0 W (q:ℂ) T
        ‖M/K-1‖≤C*r^(n+1) ∧ M≠0 ∧
          ‖crossoverRankOneRadialMoment n 1 W (q:ℂ) T/M-(1-(q:ℂ)/T)‖≤2*r^(n+1) := by
  obtain ⟨η,d,r,hη,hd,hd',hr,hr',H⟩ := exists_crossoverRankOne_regularAngularChart hq₀ hq₁
  let C := (1-d)⁻¹
  have hC : 0<C := inv_pos.mpr (sub_pos.mpr hd')
  have hDecay : Tendsto (fun n : ℕ ↦ r^(n+1)/(1-d)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr'
    simpa only [pow_succ,zero_mul,zero_div] using (h.mul_const r).div_const (1-d)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hDecay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  refine ⟨η,r,C,hη,hr,hr',hC,N,?_⟩
  intro n hn q p x hq hq' ha W T K M
  have hT := (norm_crossoverRankOneAngularFactor_sub_one_le p x).trans
    ((div_le_self (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans ha)
  obtain ⟨hT₀,hqD,hqR⟩ := H hq hq' hT
  have hZ := crossoverRankOneRadialMoment_zero_relative n (q:ℂ) T hT₀ hd hd' hqD hqR
  refine ⟨?_,crossoverRankOneRadialMoment_one_mean_error n (q:ℂ) T hT₀ hqR
    (hZ.trans (hN n hn).le)⟩
  exact hZ.trans_eq (by unfold C; ring)

end NHBandPoisson
