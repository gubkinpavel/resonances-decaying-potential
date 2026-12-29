module

public import ResonanceSets.PhaseChange

/-!
# The sharp rate: the potential cannot decay faster

If `b = e^{ia sin(βk)} b₀`, where `b₀` has exponential type, then `|b(k)| ≤ exp(C e^{θ Im k})` in the
upper half-plane is impossible for `θ < |β|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Real Metric

namespace ResonanceSets

variable {V : ℝ → ℝ}

/-- Points near the top of a circle. -/
theorem arc_bounds {r θ h : ℝ} (hr : 0 < r) (hh : h ≤ r) (hθ : |θ - π / 2| ≤ h / r) :
    |(circleMap 0 r θ).re| ≤ h ∧ r / 2 ≤ (circleMap 0 r θ).im := by
  have e : circleMap 0 r θ = ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * I := by
    rw [circleMap, zero_add, Complex.exp_mul_I]; push_cast; ring
  have h1 : h / r ≤ 1 := (div_le_one hr).2 hh
  rw [e]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  constructor
  · rw [abs_mul, abs_of_pos hr, ← Real.sin_pi_div_two_sub]
    calc _ ≤ r * |π / 2 - θ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hr.le
      _ ≤ r * (h / r) := by rw [abs_sub_comm]; gcongr
      _ = h := by field_simp
  · rw [show θ = (θ - π / 2) + π / 2 by ring, Real.sin_add_pi_div_two]
    have h2 := Real.one_sub_sq_div_two_le_cos (x := θ - π / 2)
    have h3 : (θ - π / 2) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hθ.trans h1)
    nlinarith

/-- A lower bound for a mean value through an arc. -/
theorem avg_ge_arc {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, analyticOrderAt f z ≠ ⊤)
    {r h m : ℝ} (hr : 0 < r) (hh0 : 0 < h) (hh : h ≤ r) (hm : 0 ≤ m)
    (hb : ∀ z : ℂ, |z.re| ≤ h → r / 2 ≤ z.im → ‖f z‖ ≤ Real.exp (-m)) :
    h / (π * r) * m ≤ circleAverage (fun z => |Real.log ‖f z‖|) 0 r := by
  classical
  have hfa : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  set g : ℂ → ℝ := fun z => if f z = 0 then m else |Real.log ‖f z‖|
  have hcod : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f z ≠ 0 := by
    have h3 : f ⁻¹' {0}ᶜ ∈ codiscrete ℂ := by
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
        by_contra h; push Not at h
        exact h0 0 (analyticOrderAt_eq_top.2 (Eventually.of_forall h))
      exact hfa.preimage_zero_mem_codiscrete hx
    exact codiscreteWithin_mono (subset_univ _) h3
  have hcg : (fun z => |Real.log ‖f z‖|) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] g := by
    filter_upwards [hcod] with z hz
    simp only [g]; rw [ite_eq_right hz]
  have i1 : CircleIntegrable (fun z => |Real.log ‖f z‖|) 0 r :=
    ((hfa.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm).abs
  have i2 : CircleIntegrable g 0 r := (circleIntegrable_congr_codiscreteWithin hcg).1 i1
  have hg0 : ∀ z, 0 ≤ g z := fun z => by simp only [g]; split_ifs <;> positivity
  rw [circleAverage_congr_codiscreteWithin hcg hr.ne', circleAverage_def, smul_eq_mul]
  have hπ := Real.pi_pos
  have h1 : h / r ≤ 1 := (div_le_one hr).2 hh
  have h2 : 0 < h / r := by positivity
  have hπ3 := Real.pi_gt_three
  have key : (2 * (h / r)) * m ≤ ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 r θ) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hsub : Icc (π / 2 - h / r) (π / 2 + h / r) ⊆ Ioc 0 (2 * π) := fun θ hθ =>
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have i3 : IntegrableOn (fun θ => g (circleMap 0 r θ)) (Ioc 0 (2 * π)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 i2
    calc (2 * (h / r)) * m = ∫ _ in Icc (π / 2 - h / r) (π / 2 + h / r), m := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
      _ ≤ ∫ θ in Icc (π / 2 - h / r) (π / 2 + h / r), g (circleMap 0 r θ) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (i3.mono_set hsub)
            measurableSet_Icc fun θ hθ => ?_
          obtain ⟨a1, a2⟩ := arc_bounds hr hh (θ := θ)
            (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
          simp only [g]
          split_ifs with h3
          · exact le_rfl
          · have h4 := hb _ a1 a2
            have h5 : Real.log ‖f (circleMap 0 r θ)‖ ≤ -m := by
              rwa [Real.log_le_iff_le_exp (norm_pos_iff.2 h3)]
            exact (by linarith : m ≤ -Real.log ‖f (circleMap 0 r θ)‖).trans (neg_le_abs _)
      _ ≤ _ := setIntegral_mono_set i3 (Eventually.of_forall fun θ => hg0 _)
          (Eventually.of_forall hsub)
  calc h / (π * r) * m = (2 * π)⁻¹ * ((2 * (h / r)) * m) := by field_simp
    _ ≤ _ := by gcongr

/-- The norm of `e^{ia sin(βk)}`. -/
theorem norm_exp_sin (a β : ℝ) (k : ℂ) : ‖cexp (I * (a * Complex.sin (β * k)))‖ =
    Real.exp (-(a * (Real.cos (β * k.re) * Real.sinh (β * k.im)))) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (Complex.sin (β * k)).im = Real.cos (β * k.re) * Real.sinh (β * k.im) := by
    have := Complex.sin_eq (β * k)
    rw [this]
    simp [← ofReal_mul, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
  simp [h1]

theorem sinh_ge {x : ℝ} (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp x
  linarith

/-- A vertical line near which `|e^{ia sin(βk)}|` is as large as possible. -/
theorem exists_centre {a β : ℝ} (ha : a ≠ 0) (hβ : β ≠ 0) :
    ∃ ξ : ℝ, ∀ u y : ℝ, 0 ≤ y → |u| ≤ 1 / |β| →
      a * (Real.cos (β * (u + ξ)) * Real.sinh (β * y)) ≤ -(|a| / 2 * Real.sinh (|β| * y)) := by
  set c := |β|
  have hc : 0 < c := abs_pos.2 hβ
  have ha0 : 0 < |a| := abs_pos.2 ha
  have hcos : ∀ u : ℝ, |u| ≤ 1 / c → 1 / 2 ≤ Real.cos (β * u) := fun u hu => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := β * u)
    have h2 : |β * u| ≤ 1 := by
      rw [abs_mul]
      calc c * |u| ≤ c * (1 / c) := by gcongr
        _ = 1 := by field_simp
    have h3 : (β * u) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
    linarith
  have hs : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.sinh (c * y) := fun y hy => Real.sinh_nonneg_iff.2 (by positivity)
  by_cases hs1 : a * β < 0
  · refine ⟨0, fun u y hy hu => ?_⟩
    have e : a * Real.sinh (β * y) = -(|a| * Real.sinh (c * y)) := by
      simp only [c]
      rcases mul_neg_iff.1 hs1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_neg h2, neg_mul, Real.sinh_neg]; ring
      · rw [abs_of_neg h1, abs_of_pos h2]; ring
    have h3 := mul_nonneg ha0.le (hs y hy)
    have h4 := hcos u hu
    rw [add_zero]
    nlinarith
  · refine ⟨π / β, fun u y hy hu => ?_⟩
    have e : a * Real.sinh (β * y) = |a| * Real.sinh (c * y) := by
      simp only [c]
      have h2 : 0 < a * β := lt_of_le_of_ne (not_lt.1 hs1) (mul_ne_zero ha hβ).symm
      rcases mul_pos_iff.1 h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos h2]
      · rw [abs_of_neg h1, abs_of_neg h2, neg_mul β, Real.sinh_neg]; ring
    have h3 := mul_nonneg ha0.le (hs y hy)
    have h4 := hcos u hu
    rw [show β * (u + π / β) = β * u + π by field_simp, Real.cos_add_pi]
    nlinarith

/-- An exponential function is not bounded by a quadratic polynomial. -/
theorem exp_beats_linear {κ D D' c r₀ : ℝ} (hκ : 0 < κ) (hD' : 0 ≤ D') (hc : 0 < c)
    (h : ∀ r, r₀ ≤ r → 0 < r → κ * Real.exp (c * r) ≤ (D' + D * r) * r) : False := by
  have h1 : Tendsto (fun r : ℝ => κ * (c ^ 3 / 6) * r) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  obtain ⟨r, h2, h3, h4⟩ := ((h1.eventually_gt_atTop (D' + D)).and
    ((eventually_ge_atTop r₀).and (eventually_ge_atTop 1))).exists
  have hr : 0 < r := by linarith
  have h5 : (c * r) ^ 3 / 6 ≤ Real.exp (c * r) := by
    have := Real.pow_div_factorial_le_exp (c * r) (by positivity) 3
    norm_num [Nat.factorial] at this ⊢
    exact this
  have h6 : κ * (c ^ 3 / 6) * r * r ^ 2 ≤ (D' + D) * r ^ 2 := by
    calc _ = κ * ((c * r) ^ 3 / 6) := by ring
      _ ≤ κ * Real.exp (c * r) := by gcongr
      _ ≤ (D' + D * r) * r := h r h3 hr
      _ ≤ (D' * r + D * r) * r := by gcongr; exact le_mul_of_one_le_right hD' h4
      _ = _ := by ring
  exact absurd (le_of_mul_le_mul_right h6 (by positivity)) (not_le.2 h2)

theorem rate_contradiction {b b₀ : ℂ → ℂ} (hb₀ : Differentiable ℂ b₀)
    (h0 : ∀ z, analyticOrderAt b₀ z ≠ ⊤) {B A a β C θ : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hg : ∀ k, ‖b₀ k‖ ≤ B * Real.exp (A * ‖k‖)) (ha : a ≠ 0) (hβ : β ≠ 0) (hθ : θ < |β|)
    (hbb : ∀ k, b k = cexp (I * (a * Complex.sin (β * k))) * b₀ k)
    (hb : ∀ k : ℂ, 0 ≤ k.im → 1 ≤ ‖k‖ → ‖b k‖ ≤ Real.exp (C * Real.exp (θ * k.im))) : False := by
  set c := |β|
  have hc : 0 < c := abs_pos.2 hβ
  have ha0 : 0 < |a| := abs_pos.2 ha
  obtain ⟨ξ, hξ⟩ := exists_centre ha hβ
  set f : ℂ → ℂ := fun z => b₀ (z + ξ)
  have hf : Differentiable ℂ f := hb₀.comp (by fun_prop)
  have hf0 : ∀ z, analyticOrderAt f z ≠ ⊤ := fun z hz => by
    rw [analyticOrderAt_eq_top] at hz
    refine h0 (z + ξ) (analyticOrderAt_eq_top.2 ?_)
    have ht : Tendsto (fun k : ℂ => k - ξ) (𝓝 (z + ξ)) (𝓝 z) := by
      have : Continuous fun k : ℂ => k - ξ := by fun_prop
      simpa using this.tendsto (z + ξ)
    filter_upwards [ht.eventually hz] with k hk
    simpa [f] using hk
  -- smallness near the top of the circle
  have hy1 : ∃ y₁ : ℝ, 1 ≤ y₁ ∧ 1 / c ≤ y₁ ∧ ∀ y, y₁ ≤ y →
      C * Real.exp (θ * y) ≤ |a| / 16 * Real.exp (c * y) := by
    have h1 : Tendsto (fun y : ℝ => Real.exp ((c - θ) * y)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
    obtain ⟨y₁, h2⟩ := eventually_atTop.1 (h1.eventually_ge_atTop (C / (|a| / 16)))
    refine ⟨max (max y₁ 1) (1 / c), (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
      fun y hy => ?_⟩
    have h3 := h2 y (((le_max_left _ _).trans (le_max_left _ _)).trans hy)
    rw [div_le_iff₀ (by positivity)] at h3
    calc _ ≤ Real.exp ((c - θ) * y) * (|a| / 16) * Real.exp (θ * y) := by gcongr
      _ = |a| / 16 * (Real.exp ((c - θ) * y) * Real.exp (θ * y)) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  obtain ⟨y₁, hy1, hyc, hy⟩ := hy1
  have hsmall : ∀ z : ℂ, |z.re| ≤ 1 / c → y₁ ≤ z.im →
      ‖f z‖ ≤ Real.exp (-(|a| / 16 * Real.exp (c * z.im))) := by
    intro z hz1 hz2
    have hz0 : 0 ≤ z.im := by linarith
    have him : (z + ξ).im = z.im := by simp
    have hre : (z + ξ).re = z.re + ξ := by simp
    have h1 := hb (z + ξ) (by rw [him]; exact hz0) (by
      have := (le_abs_self _).trans (abs_im_le_norm (z + ξ)); rw [him] at this; linarith)
    rw [hbb, norm_mul, norm_exp_sin, him, hre] at h1
    have h2 := hξ z.re z.im hz0 hz1
    have h3 := sinh_ge (x := c * z.im) (by
      calc 1 = c * (1 / c) := by field_simp
        _ ≤ _ := by gcongr; exact hyc.trans hz2)
    have h4 := hy z.im hz2
    set t := a * (Real.cos (β * (z.re + ξ)) * Real.sinh (β * z.im))
    calc ‖f z‖ = Real.exp t * (Real.exp (-t) * ‖b₀ (z + ξ)‖) := by
          rw [← mul_assoc, ← Real.exp_add]; simp [f]
      _ ≤ Real.exp t * Real.exp (C * Real.exp (θ * z.im)) := by gcongr
      _ = Real.exp (t + C * Real.exp (θ * z.im)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          gcongr
          have h5 : |a| / 2 * (Real.exp (c * z.im) / 4) ≤ |a| / 2 * Real.sinh (c * z.im) := by gcongr
          linarith
  obtain ⟨c₀, hc₀, hJ⟩ := avg_abs_log hf
  -- comparison of the mean values
  have main : ∀ r : ℝ, 2 * y₁ ≤ r →
      1 / c / (π * r) * (|a| / 16 * Real.exp (c * (r / 2))) ≤ 2 * (B + A * |ξ| + A * r) + c₀ := by
    intro r hr
    have hr0 : 0 < r := by linarith
    refine (avg_ge_arc hf hf0 hr0 (h := 1 / c) (by positivity) (by linarith) (by positivity)
      fun z hz1 hz2 => (hsmall z hz1 (by linarith)).trans (by gcongr)).trans ?_
    refine hJ r _ (by linarith) (by positivity) fun z hz => (hg _).trans ?_
    have h1 : ‖z + ξ‖ ≤ r + |ξ| := by
      refine (norm_add_le _ _).trans ?_
      rw [hz, norm_real, Real.norm_eq_abs]
    calc _ ≤ Real.exp B * Real.exp (A * (r + |ξ|)) := by
          gcongr; linarith [Real.add_one_le_exp B]
      _ = _ := by rw [← Real.exp_add]; ring_nf
  -- the exponential wins
  refine exp_beats_linear (κ := 1 / c / π * (|a| / 16)) (D := A * 2) (D' := 2 * (B + A * |ξ|) + c₀)
    (c := c / 2) (r₀ := 2 * y₁) (by positivity) (by positivity) (by positivity)
    fun r hr hr0 => ?_
  calc _ = 1 / c / (π * r) * (|a| / 16 * Real.exp (c * (r / 2))) * r := by
        rw [show c * (r / 2) = c / 2 * r by ring]; field_simp
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (main r hr) hr0.le).trans (le_of_eq ?_); ring

/-- Exponential moments on the right half-line under a one-sided bound. -/
theorem wtail_rate (hV : EM V) {d X η : ℝ} (hd : 0 < d) (hη : 1 / d < η)
    (h : ∀ x, X ≤ x → |V x| ≤ Real.exp (-(d * (x * Real.log x)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
      wtail (cpx V) s 0 ≤ Real.exp (C * Real.exp (η * s)) := by
  set X' := max X 1
  have hX1 : 1 ≤ X' := le_max_right _ _
  set J := ∫ y : ℝ, Real.exp (-|y|)
  have hJ : 0 ≤ J := integral_nonneg fun _ => (Real.exp_pos _).le
  set N := ∫ y, ‖V y‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  set δ := η - 1 / d
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hη0 : 0 < η := lt_trans (by positivity) hη
  set c := Real.exp (1 / d) * (1 + 1 / δ)
  refine ⟨J + N + X' / η + c, by positivity, fun s hs => ?_⟩
  have hexp : ∀ r : ℝ, 1 ≤ r → s * r - d * (r * Real.log r) ≤ -r + c * Real.exp (η * s) := by
    intro r hr
    have h0 : 0 ≤ c * Real.exp (η * s) := by positivity
    rcases le_total ((s + 1) / d) (Real.log r) with h | h
    · rw [div_le_iff₀ hd] at h
      nlinarith
    · have h1 : 0 ≤ Real.log r := Real.log_nonneg hr
      have h2 : r ≤ Real.exp ((s + 1) / d) := (Real.log_le_iff_le_exp (by linarith)).1 h
      have h4 : s + 1 ≤ (1 + 1 / δ) * Real.exp (δ * s) := by
        have h5 := Real.add_one_le_exp (δ * s)
        have h6 : 1 / δ * (δ * s) = s := by field_simp
        have h7 : 0 ≤ δ * s := by positivity
        have h8 : 0 < 1 / δ := by positivity
        nlinarith
      calc s * r - d * (r * Real.log r) ≤ -r + (s + 1) * r := by
            nlinarith [mul_nonneg hd.le (mul_nonneg (by linarith : 0 ≤ r) h1)]
        _ ≤ -r + (1 + 1 / δ) * Real.exp (δ * s) * Real.exp ((s + 1) / d) := by gcongr
        _ = -r + (1 + 1 / δ) * (Real.exp (δ * s) * Real.exp ((s + 1) / d)) := by ring
        _ = -r + (1 + 1 / δ) * (Real.exp (1 / d) * Real.exp (η * s)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 3; simp only [δ]; ring
        _ = _ := by simp only [c]; ring
  set E := Real.exp (X' * s + c * Real.exp (η * s))
  have hc0 : 0 ≤ c * Real.exp (η * s) := by positivity
  have hi1 : Integrable fun y : ℝ => E * Real.exp (-|y|) := integrable_exp_neg_abs'.const_mul _
  have hi2 : Integrable fun y : ℝ => E * ‖V y‖ := hV.integrable.norm.const_mul _
  have h1 : wtail (cpx V) s 0 ≤ (J + N) * E := by
    calc _ ≤ ∫ y in Ioi (0 : ℝ), (E * Real.exp (-|y|) + E * ‖V y‖) := by
          refine setIntegral_mono_on (hV.ofReal.mul_exp s).integrableOn (hi1.add hi2).integrableOn
            measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 < y := hy
          simp only [cpx, norm_real]
          rcases le_total X' y with h3 | h3
          · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
            rw [Real.norm_eq_abs, abs_of_pos hy0]
            calc _ ≤ Real.exp (-(d * (y * Real.log y))) * Real.exp (s * y) := by
                  gcongr; exact h y ((le_max_left _ _).trans h3)
              _ = Real.exp (s * y - d * (y * Real.log y)) := by rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp ((X' * s + c * Real.exp (η * s)) + -y) := by
                  gcongr
                  have := hexp y (hX1.trans h3)
                  have : 0 ≤ X' * s := by positivity
                  linarith
              _ = _ := Real.exp_add _ _
          · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
            have : s * y ≤ s * X' := by gcongr
            linarith
      _ ≤ ∫ y, (E * Real.exp (-|y|) + E * ‖V y‖) :=
          setIntegral_le_integral (hi1.add hi2) (Eventually.of_forall fun y => by positivity)
      _ = _ := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
          simp only [J, N]; ring
  refine h1.trans ?_
  have h2 : 1 ≤ Real.exp (η * s) := Real.one_le_exp (by positivity)
  have h3 : J + N ≤ Real.exp ((J + N) * Real.exp (η * s)) := by
    calc _ ≤ (J + N) * Real.exp (η * s) := le_mul_of_one_le_right (by positivity) h2
      _ ≤ _ := by linarith [Real.add_one_le_exp ((J + N) * Real.exp (η * s))]
  have h4 : X' * s ≤ X' / η * Real.exp (η * s) := by
    calc X' * s = X' / η * (η * s) := by field_simp
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (η * s)]
  calc _ ≤ Real.exp ((J + N) * Real.exp (η * s)) *
        Real.exp (X' / η * Real.exp (η * s) + c * Real.exp (η * s)) := by simp only [E]; gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **Proposition 7.2**, (7.3): the potential does not decay faster than `e^{-(2/|β|) x log x}`. -/
theorem no_faster_decay (hV : EM V) {b₀ : ℂ → ℂ} (hb₀ : Differentiable ℂ b₀)
    (h0 : ∀ z, analyticOrderAt b₀ z ≠ ⊤) {B A a β d X : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hg : ∀ k, ‖b₀ k‖ ≤ B * Real.exp (A * ‖k‖)) (ha : a ≠ 0) (hβ : β ≠ 0) (hd : 2 / |β| < d)
    (hbb : ∀ k, bJ (cpx V) k = cexp (I * (a * Complex.sin (β * k))) * b₀ k)
    (h : ∀ x, X ≤ x → |V x| ≤ Real.exp (-(d * (x * Real.log x)))) : False := by
  have hc : 0 < |β| := abs_pos.2 hβ
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have h1 : 1 / d < |β| / 2 := by
    rw [div_lt_iff₀ hc] at hd
    rw [div_lt_div_iff₀ hd0 (by norm_num)]; linarith
  obtain ⟨η, hη1, hη2⟩ := exists_between h1
  have hη0 : 0 < η := lt_trans (by positivity) hη1
  obtain ⟨C, hC, hW⟩ := wtail_rate hV hd0 hη1 h
  set m := wtail (refl (cpx V)) 0 0
  have hm : 0 ≤ m := wtail_nonneg _ _ _
  set F := 12 * cst (cpx V) ^ 3 * (2 * (1 + m))
  have hF : 0 ≤ F := by have := (cst_bounds (cpx V)).1; positivity
  refine rate_contradiction (C := F + C) (θ := 2 * η) hb₀ h0 hB hA hg ha hβ (by linarith) hbb
    fun k hk hk1 => ?_
  have hs1 : sig (-k) = 2 * k.im := by
    simp only [sig, neg_im]; rw [max_eq_right (by linarith)]; ring
  set M := Real.exp (C * Real.exp (η * (2 * k.im)))
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have h2 := norm_bJ_le hV.ofReal hk1 (m := M) (m' := m) (by rw [hs1]; exact hW _ (by linarith))
    (by rw [sig_eq_zero hk])
  have hE : 1 ≤ Real.exp (2 * η * k.im) := Real.one_le_exp (by positivity)
  have hcst := (cst_bounds (cpx V)).1
  calc _ ≤ 12 * cst (cpx V) ^ 3 * ((2 * M) * (1 + m)) := h2.trans (by gcongr; linarith)
    _ = F * M := by simp only [F]; ring
    _ ≤ Real.exp (F * Real.exp (2 * η * k.im)) * M := by
        gcongr
        calc F ≤ F * Real.exp (2 * η * k.im) := le_mul_of_one_le_right hF hE
          _ ≤ _ := by linarith [Real.add_one_le_exp (F * Real.exp (2 * η * k.im))]
    _ = _ := by simp only [M]; rw [← Real.exp_add]; ring_nf

end ResonanceSets
