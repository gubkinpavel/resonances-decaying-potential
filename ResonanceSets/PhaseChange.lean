module

public import ResonanceSets.SmoothDecay
public import ResonanceSets.CircleLog
public import ResonanceSets.Inverse
public import ResonanceSets.ParityNec

/-!
# Changing the phase of the reflection numerator

Proposition 7.2 without the sharp rate.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set Polynomial

namespace ResonanceSets

variable {q : ℝ → ℂ} {V V₀ : ℝ → ℝ} {L : ℝ} {φ : ℂ → ℂ} {w b : ℂ → ℂ} {K : Finset ℝ}

/-- An entire function that is real on the real line. -/
theorem conj_of_real (hφ : Differentiable ℂ φ) (hreal : ∀ x : ℝ, (φ x).im = 0) (k : ℂ) :
    φ (conj k) = conj (φ k) := by
  have hd : Differentiable ℂ fun k => conj (φ (conj k)) := fun k => by
    simpa [Function.comp_def] using (hφ (conj k)).conj_conj
  have h1 : AnalyticOnNhd ℂ φ univ := fun z _ => hφ.analyticAt z
  have h2 : AnalyticOnNhd ℂ (fun k => conj (φ (conj k))) univ := fun z _ => hd.analyticAt z
  have h3 := h1.eq_of_frequently_eq h2 (z₀ := 0) (by
    have ht : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def] using this
      · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
        positivity
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    rw [conj_ofReal]
    exact (conj_eq_iff_im.2 (hreal _)).symm)
  have := congrFun h3 (conj k)
  simpa using this

/-- The change of phase preserves the scattering data. -/
theorem ScatData.phase (h : ScatData w b K) (hφ : Differentiable ℂ φ) (hodd : ∀ k, φ (-k) = -φ k)
    (hreal : ∀ x : ℝ, (φ x).im = 0) : ScatData w (fun k => cexp (I * φ k) * b k) K := by
  have h0 : φ 0 = 0 := by
    have := hodd 0; rw [neg_zero] at this
    exact self_eq_neg.1 this
  have hc := conj_of_real hφ hreal
  have hdb := h.db
  refine ⟨h.dw, by fun_prop, fun k => ?_, h.symw, fun k => ?_, ?_, h.pos, h.zeros, fun κ hκ => ?_,
    h.asym⟩
  · have e : cexp (I * φ k) * cexp (I * φ (-k)) = 1 := by
      rw [← Complex.exp_add, hodd]; ring_nf; simp
    linear_combination h.unit k - b k * b (-k) * e
  · rw [h.symb, map_mul, ← exp_conj, hodd, hc, map_mul, conj_I]
    congr 2; ring
  · simp only [h0, mul_zero, Complex.exp_zero, one_mul]; exact h.zero
  · obtain ⟨h1, N, hN, h2⟩ := h.eig κ hκ
    have h3 : φ (κ * I) = -conj (φ (κ * I)) := by
      rw [← hc, ← hodd]; congr 1; simp
    have h4 : (φ (κ * I)).re = 0 := by
      have := congrArg re h3; simp at this; linarith
    have h5 : cexp (I * φ (κ * I)) = ((Real.exp (-(φ (κ * I)).im) : ℝ) : ℂ) := by
      rw [ofReal_exp]; congr 1; apply Complex.ext <;> simp [h4]
    refine ⟨h1, N * Real.exp (-(φ (κ * I)).im), by positivity, ?_⟩
    rw [h5]; push_cast
    linear_combination cexp (-((φ (κ * I)).im : ℂ)) * h2

/-! ### Translations -/

theorem EM.shift (hq : EM q) (h : ℝ) : EM fun x => q (x + h) := by
  refine ⟨hq.1.comp_measurePreserving (measurePreserving_add_right volume h), fun c => ?_⟩
  have h1 := ((hq.2 |c|).comp_add_right h).mul_const (Real.exp (|c| * |h|))
  refine h1.mono' ((hq.1.comp_measurePreserving (measurePreserving_add_right volume h)).norm.mul
    (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
  gcongr
  have h2 : |x| ≤ |x + h| + |h| := by
    calc |x| = |(x + h) - h| := by ring_nf
      _ ≤ _ := abs_sub _ _
  calc c * |x| ≤ |c| * |x| := by gcongr; exact le_abs_self c
    _ ≤ |c| * (|x + h| + |h|) := by gcongr
    _ = _ := by ring

theorem integral_Ioi_shift (f : ℝ → ℂ) (h x : ℝ) :
    ∫ y in Ioi x, f (y + h) = ∫ y in Ioi (x + h), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi (x + h)).indicator f) h]
  congr 1; ext y
  by_cases hy : x < y
  · rw [indicator_of_mem (show y ∈ Ioi x from hy), indicator_of_mem (by simpa using hy)]
  · rw [indicator_of_notMem (show y ∉ Ioi x from hy), indicator_of_notMem (by simpa using hy)]

theorem voltIt_shift (q : ℝ → ℂ) (k : ℂ) (h : ℝ) (n : ℕ) (x : ℝ) :
    voltIt (fun x => q (x + h)) k n x = voltIt q k n (x + h) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [voltIt, volt]
    rw [← integral_Ioi_shift]
    congr 1; ext y
    rw [ih, show y + h - (x + h) = y - x by ring]

theorem jostA_shift (q : ℝ → ℂ) (k : ℂ) (h x : ℝ) :
    jostA (fun x => q (x + h)) k x = jostA q k (x + h) := by
  simp only [jostA, voltIt_shift]

/-- A potential with the phase `e^{2ihk}` is a translate. -/
theorem ae_eq_shift (hV : EM V) (hV₀ : EM V₀) (h : ℝ) (hw : wJ (cpx V) = wJ (cpx V₀))
    (hb : ∀ k, bJ (cpx V) k = cexp (2 * I * k * h) * bJ (cpx V₀) k) :
    ∀ᵐ x : ℝ, V x = V₀ (x + h) := by
  obtain ⟨K, -, hS⟩ := exists_scatData hV
  have e : ∀ x k, jostA (cpx V) k x = jostA (fun x => cpx V₀ (x + h)) k x := fun x k => by
    rw [jostA_shift]
    have f0 := fp_jostA hV₀.ofReal (x + h)
    have f1 : FP (wJ (cpx V)) (bJ (cpx V)) x 1 (fun k => jostA (cpx V₀) k (x + h))
        fun k => jostA (refl (cpx V₀)) k (-(x + h)) := by
      refine ⟨f0.da, f0.dg, fun k => ?_, f0.bound⟩
      have := f0.rel k
      rw [hw, hb]
      refine this.trans ?_
      have e1 : cexp (2 * I * k * ((x + h : ℝ) : ℂ)) =
          cexp (2 * I * k * h) * cexp (2 * I * k * x) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      change wJ (cpx V₀) k * _ - bJ (cpx V₀) k * cexp (2 * I * k * ((x + h : ℝ) : ℂ)) * _ = _
      rw [e1]; ring
    exact congrFun (FP.unique hS (fp_jostA hV.ofReal x) f1).1 k
  have h1 : ∀ n : ℕ, ∀ᵐ x : ℝ, -(n : ℝ) < x → cpx V x = cpx V₀ (x + h) := fun n =>
    ae_eq_of_jostA hV.ofReal (hV₀.ofReal.shift h) (k := ((1 : ℝ) : ℂ)) (fun x _ => e x _)
      fun x _ => jostA_ne_zero hV one_ne_zero x
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  have := hx n (by linarith)
  simpa [cpx] using this

/-! ### The phase of a potential with compact support -/

theorem bJ_ne_zero (hV : EM V) (h0 : ¬ ∀ᵐ x : ℝ, V x = 0) (z : ℂ) :
    analyticOrderAt (bJ (cpx V)) z ≠ ⊤ := fun hz => by
  have dB := differentiable_bJ hV.ofReal
  have h1 : AnalyticOnNhd ℂ (bJ (cpx V)) univ := fun z _ => dB.analyticAt z
  have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
    (analyticOrderAt_eq_top.1 hz)
  refine h0 ?_
  have h3 : ∀ n : ℕ, ∀ᵐ x : ℝ, -(n : ℝ) < x → V x = 0 := fun n =>
    ae_zero_right hV (C := 0) fun k _ => by
      rw [h2 (mem_univ k)]; simp
  filter_upwards [ae_all_iff.2 h3] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  exact hx n (by linarith)

/-- If both potentials have compact support, then the phase is linear. -/
theorem phase_linear (hV : EM V) (hV₀ : EM V₀) (h0 : ¬ ∀ᵐ x : ℝ, V₀ x = 0)
    (hφ : Differentiable ℂ φ) (hodd : ∀ k, φ (-k) = -φ k) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hb : ∀ k, bJ (cpx V) k = cexp (I * φ k) * bJ (cpx V₀) k) (hc₀ : EssCompactSupport V₀)
    (hc : EssCompactSupport V) : ∃ α : ℝ, ∀ k : ℂ, φ k = α * k := by
  obtain ⟨B, A, hB, hA, h1⟩ := expType_of_compact hV hc
  obtain ⟨B', A', hB', hA', h2⟩ := expType_of_compact hV₀ hc₀
  have key : ∀ B A C : ℝ, 0 ≤ B → 0 ≤ A → B + A ≤ C → ∀ k : ℂ,
      B * Real.exp (A * ‖k‖) ≤ Real.exp (C * (1 + ‖k‖) ^ 1) := fun B A C hB hA hC k => by
    have hk := norm_nonneg k
    calc _ ≤ Real.exp B * Real.exp (A * ‖k‖) := by
          gcongr; linarith [Real.add_one_le_exp B]
      _ = Real.exp (B + A * ‖k‖) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          rw [pow_one]; gcongr
          nlinarith [mul_nonneg hB hk]
  obtain ⟨p, hp, hpe⟩ := log_quotient_poly (g := fun k => I * φ k) (N := 1)
    (C := (B + A) + (B' + A')) (differentiable_bJ hV.ofReal) (differentiable_bJ hV₀.ofReal)
    (by fun_prop) (bJ_ne_zero hV₀ h0) (fun k => by rw [mul_comm]; exact hb k) (by positivity)
    (fun k => (h1 k).trans (key _ _ _ hB hA (by linarith) k))
    fun k => (h2 k).trans (key _ _ _ hB' hA' (by linarith) k)
  have e0 : φ 0 = 0 := by
    have := hodd 0; rw [neg_zero] at this
    exact self_eq_neg.1 this
  have e1 : ∀ k, I * φ k = p.coeff 1 * k + p.coeff 0 := fun k => by
    rw [← hpe, Polynomial.eq_X_add_C_of_natDegree_le_one hp]; simp
  have e2 : p.coeff 0 = 0 := by have := e1 0; simpa [e0] using this.symm
  have e3 : ∀ k, φ k = φ 1 * k := fun k => by
    have h3 := e1 k
    have h4 := e1 1
    rw [e2] at h3 h4
    have : I * φ k = I * (φ 1 * k) := by linear_combination h3 - k * h4
    exact mul_left_cancel₀ I_ne_zero this
  refine ⟨(φ 1).re, fun k => ?_⟩
  have h5 : ((φ 1).re : ℂ) = φ 1 := by
    apply Complex.ext
    · simp
    · have := hreal 1; rw [ofReal_one] at this; simp [this]
  rw [h5, e3 k]

/-- The strip decay of `e^{iφ} b₀`. -/
theorem stripDecay_phase {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : ∀ k : ℂ, ‖b k‖ ≤ C * Real.exp (A * |k.im|) * ((1 + ‖k‖) ^ 4)⁻¹)
    (hstrip : ∀ Y : ℝ, ∃ C : ℝ, ∀ k : ℂ, |k.im| ≤ Y → |(φ k).im| ≤ C) :
    StripDecay fun k => cexp (I * φ k) * b k := fun Y => by
  obtain ⟨M, hM⟩ := hstrip Y
  refine ⟨Real.exp M * (C * Real.exp (A * Y)), fun k hk => ?_⟩
  have h1 : ‖cexp (I * φ k)‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]; gcongr
    have := neg_abs_le (φ k).im
    simp; linarith [hM k hk]
  rw [norm_mul, mul_assoc]
  calc _ ≤ Real.exp M * (C * Real.exp (A * |k.im|) * ((1 + ‖k‖) ^ 4)⁻¹) := by gcongr; exact hb k
    _ ≤ _ := by gcongr

theorem Test.of_smooth (hs : ContDiff ℝ (⊤ : ℕ∞) V₀) (hc : HasCompactSupport V₀) :
    ∃ L : ℝ, 0 < L ∧ Test L (cpx V₀) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨|R| + 1, by positivity, ofRealCLM.contDiff.comp hs, fun t ht => ?_⟩
  have : V₀ t = 0 := by
    by_contra h
    have h1 := hR t (subset_tsupport _ h)
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self R]
  simp [cpx, this]

end ResonanceSets
