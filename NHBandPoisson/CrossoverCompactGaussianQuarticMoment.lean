module

public import NHBandPoisson.CrossoverCompactAngularQuarticTraceExpansion
public import NHBandPoisson.CrossoverCompactGaussianFourthTrace

/-! Polarization expresses the filtered compact quartic Gaussian
mean in terms of four marginal fourth moments and one commutator. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "V[" k "]" => J[k]→ℝ

def crossoverCompactGaussianQuarticMean (k : ℕ) (q r a d : ℝ) : ℝ :=
  let m := 2*(k:ℝ)^3+k
  let comm := (r*a)^2*(2*(k:ℝ)*((k:ℝ)^2-1))
  ((3*q-1)/648)*(r^4+(a^2+d^2)^2+(a^2+(r+d)^2)^2)*m-
    (q/648)*(a^2+(r-d)^2)^2*m+
    ((1-6*q)/648)*comm

set_option maxHeartbeats 8000000 in
theorem integral_crossoverCompactStandardizedQuartic_adjacent (k : ℕ) (q r a d : ℝ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    (∫ x : V[k]×V[k],crossoverCompactStandardizedQuartic q (r • x.2,a • x.1+d • x.2) ∂γ.prod γ)=
      crossoverCompactGaussianQuarticMean k q r a d := by
  intro γ
  let P := crossoverCompactFrobeniusCoordinates k
  let ν := γ.prod γ
  let F (a b : ℝ) (x : V[k]×V[k]) := ((P (a • x.1+b • x.2))^4).trace.re
  let G (x : V[k]×V[k]) := crossoverCompactStandardizedCommutator (r • x.2,a • x.1+d • x.2)
  let m := 2*(k:ℝ)^3+k
  have hMoment (a b : ℝ) : Integrable (F a b) ν ∧ (∫ x,F a b x ∂ν)=(a^2+b^2)^2*m :=
    integrable_and_integral_crossoverCompactGaussianTraceFourth_linearCombination k a b
  let L := (3*q-1)/648
  let M := q/648
  let N := (1-6*q)/648
  have hRead (x : V[k]×V[k]) :
      crossoverCompactStandardizedQuartic q (r • x.2,a • x.1+d • x.2)=
        (L*(F 0 r x+F a d x+F a (r+d) x)-M*F (-a) (r-d) x)+N*G x := by
    have h := crossoverCompactAngularLogQuartic_re_polarized q (P (r • x.2)) (P (a • x.1+d • x.2))
      (isHermitian_crossoverCompactFrobeniusCoordinates (r • x.2))
      (isHermitian_crossoverCompactFrobeniusCoordinates (a • x.1+d • x.2))
    have hp : r • x.2+(a • x.1+d • x.2)=a • x.1+(r+d) • x.2 := by
      rw [add_smul]
      abel
    have hm : r • x.2-(a • x.1+d • x.2)=(-a) • x.1+(r-d) • x.2 := by
      rw [sub_smul,neg_smul]
      abel
    have hp' : P (r • x.2) + P (a • x.1+d • x.2)=P (a • x.1+(r+d) • x.2) := by
      rw [← map_add,hp]
    have hm' : P (r • x.2) - P (a • x.1+d • x.2)=P ((-a) • x.1+(r-d) • x.2) := by
      rw [← map_sub,hm]
    rw [hp',hm'] at h
    simpa only [crossoverCompactStandardizedQuartic,F,G,crossoverCompactStandardizedCommutator,
      zero_smul,zero_add,L,M,N] using h
  have hG : Integrable G ν := by
    have h := integrable_crossoverCompactStandardizedCommutator_independent k
    exact (h.const_mul ((r*a)^2)).congr (ae_of_all _ fun x ↦ (crossoverCompactStandardizedCommutator_adjacent k r a d x).symm)
  have hGI : (∫ x,G x ∂ν)=(r*a)^2*(2*(k:ℝ)*((k:ℝ)^2-1)) :=
    integral_crossoverCompactStandardizedCommutator_adjacent k r a d
  change (∫ x,crossoverCompactStandardizedQuartic q (r • x.2,a • x.1+d • x.2) ∂ν)=_
  simp_rw [hRead]
  have hS := ((hMoment 0 r).1.add (hMoment a d).1).add (hMoment a (r+d)).1
  erw [integral_add ((hS.const_mul L).sub ((hMoment (-a) (r-d)).1.const_mul M)) (hG.const_mul N),
    integral_sub (hS.const_mul L) ((hMoment (-a) (r-d)).1.const_mul M),integral_const_mul,
    integral_add ((hMoment 0 r).1.add (hMoment a d).1) (hMoment a (r+d)).1,
    integral_add (hMoment 0 r).1 (hMoment a d).1,
    (hMoment 0 r).2,(hMoment a d).2,(hMoment a (r+d)).2,
    integral_const_mul,(hMoment (-a) (r-d)).2,integral_const_mul,hGI]
  dsimp only [crossoverCompactGaussianQuarticMean,L,M,N,m]
  ring

theorem crossoverCompactGaussianQuarticMean_zero_paper (k : ℕ) (r a d : ℝ)
    (hr : r^2=3*Real.sqrt 3/2) (hd : d=(Real.sqrt 3-2)*r)
    (ha : a^2=(3*Real.sqrt 3/2)*(1-(Real.sqrt 3-2)^2)) :
    crossoverCompactGaussianQuarticMean k 0 r a d=
      (Real.sqrt 3/4-1/2)*(k:ℝ)^3-(k:ℝ)/16 := by
  let s := Real.sqrt 3
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hVar : a^2+d^2=3*s/2 := by
    rw [ha,hd,mul_pow,hr]
    change (3*s/2)*(1-(s-2)^2)+(s-2)^2*(3*s/2)=_
    ring
  have hSum : a^2+(r+d)^2=3*s*(s-1) := by
    rw [ha,show r+d=s*(r)-r by rw [hd]; dsimp [s]; ring]
    rw [show s*r-r=(s-1)*r by ring,mul_pow,hr]
    change (3*s/2)*(1-(s-2)^2)+(s-1)^2*(3*s/2)=_
    ring
  have hr4 : r^4=27/4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hr,div_pow,mul_pow]
    change 3^2*s^2/2^2=_
    rw [hs]
    norm_num
  have hVarSq : (a^2+d^2)^2=27/4 := by
    rw [hVar,div_pow,mul_pow,hs]
    norm_num
  have hSumSq : (a^2+(r+d)^2)^2=108-54*s := by
    rw [hSum,mul_pow,mul_pow,hs]
    nlinarith [sq_nonneg s]
  have hComm : (r*a)^2=27*s-81/2 := by
    rw [mul_pow,hr,ha]
    change (3*s/2)*((3*s/2)*(1-(s-2)^2))=_
    calc
      _ = (9/4)*s^2*(1-(s^2-4*s+4)) := by ring
      _ = _ := by rw [hs]; ring
  simp only [crossoverCompactGaussianQuarticMean,hr4,hVarSq,hSumSq,hComm]
  dsimp only [s]
  ring

end NHBandPoisson
