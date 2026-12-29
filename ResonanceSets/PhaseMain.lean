module

public import ResonanceSets.RateUpper
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Proposition 7.2: change of phase
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace ResonanceSets

variable {V V₀ : ℝ → ℝ} {φ : ℂ → ℂ} {K : Finset ℝ}

/-- One end of the sharp rate. -/
theorem rate_end {U : ℝ → ℝ} (hU : EM U) {b₀ : ℂ → ℂ} (hb₀ : Differentiable ℂ b₀)
    (h0 : ∀ z, analyticOrderAt b₀ z ≠ ⊤) {C A B D a β : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : ScatData (wJ (cpx U)) (bJ (cpx U)) K)
    (h1 : ∀ k : ℂ, ‖b₀ k‖ ≤ C * Real.exp (A * |k.im|) * ((1 + ‖k‖) ^ 4)⁻¹)
    (h2 : ∀ k, ‖b₀ k‖ ≤ B * Real.exp (D * ‖k‖)) (ha : a ≠ 0) (hβ : β ≠ 0)
    (hbb : ∀ k, bJ (cpx U) k = cexp (I * (a * Complex.sin (β * k))) * b₀ k)
    (hest : ∀ Y S, topY K ≤ Y → LineBound (wJ (cpx U)) (bJ (cpx U)) Y S →
      ∀ x, S * Real.exp (-2 * Y * x) ≤ 1 / 4 → |U x| ≤ 16 * Real.pi * (S * Real.exp (-2 * Y * x))) :
    liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖U x‖ₑ) atTop
      = ((2 / |β| : ℝ) : EReal) := by
  refine liminf_rate (fun d hd => ?_) fun d hd h => ?_
  · obtain ⟨Y₀, hY₀⟩ := lineBound_sin hs hC h1 hbb
    refine decay_of_lines (C := 2 * C) (A := A) (a := a) (Y₀ := max Y₀ (topY K)) (by positivity)
      (abs_pos.2 hβ) hd fun Y S hY hS x hx => ?_
    refine hest Y S ((le_max_right _ _).trans hY) ?_ x hx
    rw [hS]; exact hY₀ Y ((le_max_left _ _).trans hY)
  · obtain ⟨X, hX⟩ := eventually_atTop.1 h
    exact no_faster_decay hU hb₀ h0 hB hD h2 ha hβ hd hbb hX

theorem EssCompactSupport.shift (h : EssCompactSupport V₀) (s : ℝ)
    (hV : ∀ᵐ x : ℝ, V x = V₀ (x + s)) : EssCompactSupport V := by
  obtain ⟨R, hR⟩ := h
  have h1 := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae hR
  refine ⟨R + |s|, ?_⟩
  filter_upwards [h1, hV] with x hx hx' hxR
  rw [hx']
  refine hx ?_
  have : |x| ≤ |x + s| + |s| := by
    calc |x| = |(x + s) - s| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

theorem wJ_refl (q : ℝ → ℂ) (k : ℂ) : wJ (refl q) k = wJ q k := by
  have : refl (refl q) = q := by ext; simp [refl]
  simp only [wJ, wr, fM, fM', this, neg_zero]
  ring

theorem jostB_eq_bJ (hV : EM V) (k : ℂ) : jostB V k = -bJ (cpx V) k / (2 * I * k) := by
  rw [jostB_eq hV]; rfl

theorem phase_change_main (V₀ : ℝ → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) V₀)
    (hsupp : HasCompactSupport V₀) (h0 : V₀ ≠ 0) (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ)
    (hodd : ∀ k, φ (-k) = -φ k) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hstrip : ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → |(φ k).im| ≤ C) :
    ∃ V : ℝ → ℝ, Continuous V ∧ SuperexpDecreasing V ∧
      (∀ E : ℝ, IsEigenvalue V E ↔ IsEigenvalue V₀ E) ∧ jostFunction V = jostFunction V₀ ∧
      (∀ k : ℂ, jostB V k = cexp (I * φ k) * jostB V₀ k) ∧
      (EssCompactSupport V ↔ ∃ α : ℝ, ∀ k : ℂ, φ k = α * k) ∧
      (∀ α : ℝ, (∀ k : ℂ, φ k = α * k) → ∀ x : ℝ, V x = V₀ (x + α / 2)) ∧
      ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (∀ k : ℂ, φ k = a * Complex.sin (b * k)) →
        liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖V x‖ₑ) atTop
          = ((2 / |b| : ℝ) : EReal) ∧
        liminf (fun x : ℝ => ((|x| * Real.log |x|)⁻¹ : ℝ) * -ENNReal.log ‖V x‖ₑ) atBot
          = ((2 / |b| : ℝ) : EReal) := by
  obtain ⟨L, hL, hT⟩ := Test.of_smooth hsmooth hsupp
  have hzero : ∀ x, L ≤ |x| → V₀ x = 0 := fun x hx => by simpa [cpx] using hT.zero x hx
  have hV₀ : SuperexpDecreasing V₀ := by
    refine ⟨hsmooth.continuous.locallyIntegrable, fun s _ => ⟨0, L, Eventually.of_forall ?_⟩⟩
    intro x hx; simp [hzero x hx]
  have hm := hV₀.em
  have hc₀ : EssCompactSupport V₀ := ⟨L, Eventually.of_forall hzero⟩
  have hne : ¬ ∀ᵐ x : ℝ, V₀ x = 0 := fun h => h0
    (hsmooth.continuous.ae_eq_iff_eq volume continuous_const |>.1 h)
  obtain ⟨C, A, hC, hA, hb⟩ := bJ_smooth_bound hm hT hL
  obtain ⟨B, D, hB, hD, hg⟩ := expType_of_compact hm hc₀
  obtain ⟨K, -, hS₀⟩ := exists_scatData hm
  have hS := hS₀.phase hφ hodd hreal
  obtain ⟨U, hUc, hUs, hw, hbU, he1, he2⟩ :=
    hS.exists_potential (stripDecay_phase hC hA hb hstrip)
  have hbU' : ∀ k, bJ (cpx U) k = cexp (I * φ k) * bJ (cpx V₀) k := congrFun hbU
  have hU := hUs.em
  have hJ : jostFunction U = jostFunction V₀ := by rw [jostFunction_eq hU, jostFunction_eq hm, hw]
  have hsh : ∀ α : ℝ, (∀ k : ℂ, φ k = α * k) → ∀ᵐ x : ℝ, U x = V₀ (x + α / 2) := fun α hα =>
    ae_eq_shift hU hm (α / 2) hw fun k => by
      rw [hbU', hα]; congr 2; push_cast; ring
  refine ⟨U, hUc, hUs, fun E => ?_, hJ, fun k => ?_, ⟨fun h => ?_, ?_⟩, fun α hα => ?_,
    fun a b ha hb' hs => ?_⟩
  · rw [isEigenvalue_iff' hU, isEigenvalue_iff' hm, hJ]
  · rw [jostB_eq_bJ hU, jostB_eq_bJ hm, hbU']; ring
  · exact phase_linear hU hm hne hφ hodd hreal hbU' hc₀ h
  · rintro ⟨α, hα⟩
    exact hc₀.shift _ (hsh α hα)
  · exact congrFun ((hUc.ae_eq_iff_eq volume
      (hsmooth.continuous.comp (by fun_prop : Continuous fun x : ℝ => x + α / 2))).1 (hsh α hα))
  · have hz := bJ_ne_zero hm hne
    have db := differentiable_bJ hm.ofReal
    refine ⟨rate_end hU db hz hC hB hD (by rw [hw, hbU]; exact hS) hb hg ha hb'
      (fun k => by rw [hbU', hs]) (by rw [hw, hbU]; exact he1), liminf_rate_neg ?_⟩
    have hUr : EM fun x => U (-x) := hU.neg_arg
    have r1 : cpx (fun x => U (-x)) = refl (cpx U) := rfl
    have r2 : bJ (refl (cpx U)) = fun k => bJ (cpx U) (-k) := funext (bJ_refl _)
    have r3 : wJ (refl (cpx U)) = wJ (cpx U) := funext (wJ_refl _)
    have hz' : ∀ z, analyticOrderAt (bJ (cpx fun x => V₀ (-x))) z ≠ ⊤ :=
      bJ_ne_zero hm.neg_arg fun h => hne (by
        simpa using (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h)
    have r4 : ∀ k, bJ (cpx fun x => V₀ (-x)) k = bJ (cpx V₀) (-k) := bJ_refl (cpx V₀)
    refine rate_end (K := K) (b₀ := bJ (cpx fun x => V₀ (-x))) (A := A) (a := -a) hUr
      (differentiable_bJ hm.neg_arg.ofReal) hz' hC hB hD ?_ (fun k => ?_) (fun k => ?_)
      (neg_ne_zero.2 ha) hb' (fun k => ?_) ?_
    · rw [r1, r2, r3, hw, hbU]; exact hS.refl
    · rw [r4]; simpa using hb (-k)
    · rw [r4]; simpa using hg (-k)
    · rw [r1, r2, r4]
      change bJ (cpx U) (-k) = _
      rw [hbU', hodd, hs]; push_cast; ring_nf
    · rw [r1, r2, r3, hw, hbU]; exact he2

/-! ### Nonnegative potentials have no eigenvalues -/

/-- A nonnegative real number inside `ℂ`. -/
def NN (z : ℂ) : Prop := z = (z.re : ℂ) ∧ 0 ≤ z.re

theorem NN.ofReal {r : ℝ} (h : 0 ≤ r) : NN (r : ℂ) := ⟨by simp, by simpa using h⟩

theorem NN.mul {z w : ℂ} (hz : NN z) (hw : NN w) : NN (z * w) := by
  rw [hz.1, hw.1, ← ofReal_mul]; exact NN.ofReal (mul_nonneg hz.2 hw.2)

theorem NN.add {z w : ℂ} (hz : NN z) (hw : NN w) : NN (z + w) := by
  rw [hz.1, hw.1, ← ofReal_add]; exact NN.ofReal (add_nonneg hz.2 hw.2)

theorem NN.integral {f : ℝ → ℂ} {x : ℝ} (h : ∀ y ∈ Ioi x, NN (f y)) :
    NN (∫ y in Ioi x, f y) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y => ((f y).re : ℂ)) fun y hy => (h y hy).1,
    integral_complex_ofReal]
  exact NN.ofReal (setIntegral_nonneg measurableSet_Ioi fun y hy => (h y hy).2)

theorem NN.tsum {f : ℕ → ℂ} (h : ∀ n, NN (f n)) : NN (∑' n, f n) := by
  rw [tsum_congr (g := fun n => ((f n).re : ℂ)) fun n => (h n).1, ← ofReal_tsum]
  exact NN.ofReal (tsum_nonneg fun n => (h n).2)

theorem kap_im {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    kap (κ * I) s = (((1 - Real.exp (-2 * κ * s)) / (2 * κ) : ℝ) : ℂ) := by
  rw [kap_eq (mul_ne_zero (ofReal_ne_zero.2 hκ.ne') I_ne_zero)]
  have e1 : 2 * I * (κ * I) = -(2 * κ : ℂ) := by linear_combination (2 * κ : ℂ) * I_mul_I
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  rw [e1]; push_cast
  rw [show -(2 * κ : ℂ) * s = -2 * κ * s by ring]
  field_simp; ring

/-- Signs of the Jost solution on the imaginary axis. -/
theorem jost_sign (hV : EM V) (hpos : ∀ x, 0 ≤ V x) {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧ fP (cpx V) (κ * I) x = p ∧ fP' (cpx V) (κ * I) x = -r := by
  have hq := hV.ofReal
  set k : ℂ := κ * I
  have hk1 : ∀ s : ℝ, 0 ≤ s → NN (kap k s) := fun s hs => by
    rw [kap_im hκ]
    exact NN.ofReal (div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))) (by positivity))
  have hV0 : ∀ y, NN (cpx V y) := fun y => NN.ofReal (hpos y)
  have hit : ∀ n y, NN (voltIt (cpx V) k n y) := by
    intro n
    induction n with
    | zero => intro y; exact ⟨by simp [voltIt], by simp [voltIt]⟩
    | succ n ih =>
      intro y
      exact NN.integral fun t ht => (hk1 _ (sub_nonneg.2 (le_of_lt ht))).mul ((hV0 t).mul (ih t))
  have ha : ∀ y, NN (jostA (cpx V) k y) := fun y => NN.tsum fun n => hit n y
  have hvolt : NN (volt (cpx V) k (jostA (cpx V) k) x) :=
    NN.integral fun t ht => (hk1 _ (sub_nonneg.2 (le_of_lt ht))).mul ((hV0 t).mul (ha t))
  have hem := em_jostA hq k
  have hdiff : NN (jostJ (cpx V) k x - 2 * κ * volt (cpx V) k (jostA (cpx V) k) x) := by
    have e : jostJ (cpx V) k x - 2 * κ * volt (cpx V) k (jostA (cpx V) k) x =
        ∫ y in Ioi x, ((Real.exp (-2 * κ * (y - x)) : ℝ) : ℂ) *
          (cpx V y * jostA (cpx V) k y) := by
      rw [jostJ, tail, volt, ← integral_const_mul, ← integral_sub hem.integrable.integrableOn]
      · congr 1; ext y
        rw [kap_im hκ]
        have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
        push_cast; field_simp; ring
      · refine Integrable.const_mul ?_ _
        refine hem.integrable.integrableOn.bdd_mul (c := 1 / (2 * κ))
          (((continuous_kap k).comp (by fun_prop)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : x < y := hy
        have h1 : Real.exp (-2 * κ * (y - x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        rw [kap_im hκ, norm_real, Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (by linarith) (by positivity))]
        gcongr; linarith [Real.exp_pos (-2 * κ * (y - x))]
    rw [e]
    exact NN.integral fun y _ => (NN.ofReal (Real.exp_pos _).le).mul ((hV0 y).mul (ha y))
  have e1 : cexp (I * k * x) = ((Real.exp (-κ * x) : ℝ) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; linear_combination (κ * x : ℂ) * I_mul_I
  have hE := Real.exp_pos (-κ * x)
  have e2 := jostA_eq hq k x
  set v := volt (cpx V) k (jostA (cpx V) k) x
  set j := jostJ (cpx V) k x
  obtain ⟨t, h1, e3⟩ : ∃ t : ℝ, 0 ≤ t ∧ j = (t : ℂ) + 2 * κ * (v.re : ℂ) :=
    ⟨(j - 2 * κ * v).re, hdiff.2, by rw [← hdiff.1, ← hvolt.1]; ring⟩
  have h2 := hvolt.2
  refine ⟨Real.exp (-κ * x) * (1 + v.re),
    Real.exp (-κ * x) * (κ + κ * v.re + t), by positivity, by positivity, ?_, ?_⟩
  · rw [fP, e1, e2, hvolt.1]; push_cast; simp
  · rw [fP', e1, e2]
    change _ * (_ - _ - j) = _
    rw [e3]
    have e4 : I * k = -κ := by linear_combination (κ : ℂ) * I_mul_I
    rw [e4]
    nth_rewrite 1 [hvolt.1]
    push_cast; ring

theorem noEigen_of_nonneg (hV : EM V) (hpos : ∀ x, 0 ≤ V x) : NoEigenvalues V := by
  intro E hE
  obtain ⟨κ, hκ, -, h0⟩ := (isEigenvalue_iff' hV E).1 hE
  rw [jostFunction_eq hV] at h0
  obtain ⟨p, r, hp, hr, e1, e2⟩ := jost_sign hV hpos hκ 0
  obtain ⟨p', r', hp', hr', e3, e4⟩ := jost_sign hV.neg_arg (fun x => hpos (-x)) hκ 0
  rw [← refl_cpx] at e3 e4
  rw [wJ, wr, fM, fM', neg_zero, e1, e2, e3, e4] at h0
  have h1 : ((-(p' * r + r' * p) : ℝ) : ℂ) = 0 := by rw [← h0]; push_cast; ring
  have h2 := ofReal_eq_zero.1 h1
  have : 0 < p' * r + r' * p := by positivity
  linarith

theorem not_determine_main :
    ∃ V W : ℝ → ℝ, Continuous V ∧ Continuous W ∧ SuperexpDecreasing V ∧ SuperexpDecreasing W ∧
      NoEigenvalues V ∧ NoEigenvalues W ∧ jostFunction V = jostFunction W ∧
      EssCompactSupport V ∧ ¬ EssCompactSupport W := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : ContDiff ℝ (⊤ : ℕ∞) (f : ℝ → ℝ) := f.contDiff
  have hz : ∀ x : ℝ, 2 ≤ |x| → f x = 0 := fun x hx => f.zero_of_le_dist (by simpa [f] using hx)
  have h0 : (f : ℝ → ℝ) ≠ 0 := fun h => by
    have h1 : f 0 = 1 := f.one_of_mem_closedBall (by simp [f])
    rw [h] at h1; simp at h1
  have hV : SuperexpDecreasing (f : ℝ → ℝ) :=
    ⟨hs.continuous.locallyIntegrable, fun s _ => ⟨0, 2, Eventually.of_forall fun x hx => by
      simp [hz x hx]⟩⟩
  have him : ∀ k : ℂ, (Complex.sin k).im = Real.cos k.re * Real.sinh k.im := fun k => by
    rw [Complex.sin_eq]
    simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
  obtain ⟨W, hWc, hWs, hE, hJ, -, hsup, -⟩ := phase_change_main f hs f.hasCompactSupport h0
    Complex.sin Complex.differentiable_sin Complex.sin_neg (fun x => by rw [him]; simp)
    fun Y => ⟨Real.sinh Y, fun k hk => by
      rw [him, abs_mul, Real.abs_sinh]
      calc _ ≤ 1 * Real.sinh |k.im| := by
            gcongr
            exact Real.abs_cos_le_one _
        _ ≤ _ := by rw [one_mul]; exact Real.sinh_le_sinh.2 hk⟩
  have hN := noEigen_of_nonneg hV.em fun x => f.nonneg' x
  refine ⟨f, W, hs.continuous, hWc, hV, hWs, hN, fun E h => hN E ((hE E).1 h), hJ.symm,
    ⟨2, Eventually.of_forall hz⟩, fun h => ?_⟩
  obtain ⟨α, hα⟩ := hsup.1 h
  have h1 := hα Real.pi
  have h2 := hα (Real.pi / 2)
  rw [Complex.sin_pi] at h1
  rw [Complex.sin_pi_div_two] at h2
  have : (1 : ℂ) = 0 := by linear_combination h2 - h1 / 2
  exact one_ne_zero this

end ResonanceSets
