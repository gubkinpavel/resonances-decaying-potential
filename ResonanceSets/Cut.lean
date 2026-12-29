module

public import ResonanceSets.Laplace
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# An entire function with one simple zero

For `T > 0` we construct an entire function `A(z) = z e^{h(z)}`, real on `ℝ`, with `A = e^{-a}` in the
slit plane, where `a` decreases faster than any power of `|Im z|` in the left half-plane, up to the
factor `e^{-T Re z}`, and decays exponentially in the right half-plane. This is the function of
Lemma 6.1; it also replaces the exponential integral of Section 5.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace ResonanceSets

/-- The properties of the function `A`. -/
structure Cut (t₀ T : ℝ) (A h a : ℂ → ℂ) : Prop where
  pos : 0 < t₀
  le : t₀ ≤ T
  dh : Differentiable ℂ h
  form : ∀ z, A z = z * cexp (h z)
  sym : ∀ z, h (conj z) = conj (h z)
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖h z‖ ≤ C * (1 + ‖z‖) * Real.exp (T * max 0 (-z.re))
  log : ∀ z ∈ slitPlane, A z = cexp (-a z)
  da : DifferentiableOn ℂ a slitPlane
  syma : ∀ z, a (conj z) = conj (a z)
  left : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.im ≠ 0 →
    ‖a z‖ ≤ C * (|z.im| ^ n)⁻¹ * Real.exp (T * max 0 (-z.re))
  right : ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re →
    ‖a z‖ ≤ C * (‖z‖ ^ n)⁻¹ * Real.exp (-t₀ * z.re)

theorem integral_inv_sq_shift (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun s : ℝ => (y ^ 2 + (x + s) ^ 2)⁻¹) ∧
      ∫ s : ℝ, (y ^ 2 + (x + s) ^ 2)⁻¹ = Real.pi / y := by
  have e : ∀ s : ℝ, (y ^ 2 + (x + s) ^ 2)⁻¹ = y⁻¹ * (y⁻¹ * (1 + (y⁻¹ * (x + s)) ^ 2)⁻¹) := by
    intro s; field_simp
  simp_rw [e]
  have hi : Integrable fun s : ℝ => (1 + (y⁻¹ * (x + s)) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy.ne')).comp_add_left x
  refine ⟨(hi.const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul,
    integral_add_left_eq_self (fun s : ℝ => (1 + (y⁻¹ * s) ^ 2)⁻¹) x,
    Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) y⁻¹,
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hy, smul_eq_mul]
  field_simp

variable {t₀ T : ℝ} {f : ℝ → ℝ}

/-- The logarithm of `A`, as an integral over a horizontal ray. -/
def cutLog (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), lap f (z + s) / (z + s)

theorem cutLog_conj (f : ℝ → ℝ) (z : ℂ) : cutLog f (conj z) = conj (cutLog f z) := by
  rw [cutLog, cutLog, ← integral_conj]
  congr 1; ext s
  rw [map_div₀, ← lap_conj, map_add, conj_ofReal]

/-- A bound for the integral over a ray. -/
theorem ray_bound (hf : SmoothOn t₀ T f) {n : ℕ} {C : ℝ}
    (hC : ∀ z, ‖z‖ ^ (n + 1) * ‖lap f z‖ ≤ C * em t₀ T z) (hC0 : 0 ≤ C) {z : ℂ} {x y E : ℝ}
    (hy : 0 < y) (h1 : ∀ s : ℝ, 0 < s → y ^ 2 + (x + s) ^ 2 ≤ ‖z + s‖ ^ 2)
    (h2 : ∀ s : ℝ, 0 < s → em t₀ T (z + s) ≤ E) :
    IntegrableOn (fun s : ℝ => lap f (z + s) / (z + s)) (Ioi 0) ∧
      ‖cutLog f z‖ ≤ C * Real.pi * (y ^ (n + 1))⁻¹ * E := by
  obtain ⟨i1, i2⟩ := integral_inv_sq_shift x hy
  have hE : 0 ≤ E := (Real.exp_pos _).le.trans (h2 1 one_pos)
  have hb : ∀ s : ℝ, 0 < s → ‖lap f (z + s) / (z + s)‖ ≤
      C * E * (y ^ n)⁻¹ * (y ^ 2 + (x + s) ^ 2)⁻¹ := by
    intro s hs
    have h3 := h1 s hs
    have h4 : y ≤ ‖z + s‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg (x + s)]) (norm_nonneg _)
    have h5 : 0 < ‖z + s‖ := hy.trans_le h4
    have h6 : ‖lap f (z + s)‖ ≤ C * E * (‖z + s‖ ^ (n + 1))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (hC _).trans (by gcongr; exact h2 s hs)
    rw [norm_div]
    calc _ ≤ C * E * (‖z + s‖ ^ (n + 1))⁻¹ / ‖z + s‖ := by gcongr
      _ = C * E * (‖z + s‖ ^ n)⁻¹ * (‖z + s‖ ^ 2)⁻¹ := by field_simp; ring
      _ ≤ _ := by gcongr
  have hi := i1.const_mul (C * E * (y ^ n)⁻¹)
  have hne : ∀ s : ℝ, s ∈ Ioi (0 : ℝ) → z + s ≠ 0 := fun s hs h0 => by
    have := h1 s hs; rw [h0, norm_zero] at this
    nlinarith [sq_nonneg (x + s), pow_pos hy 2]
  constructor
  · refine Integrable.mono' hi.integrableOn (ContinuousOn.aestronglyMeasurable (fun s hs => ?_)
      measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => hb s hs)
    have := hf.differentiable_lap.continuous
    exact ((by fun_prop : Continuous fun s : ℝ => lap f (z + s)).continuousAt.div
      (by fun_prop : Continuous fun s : ℝ => z + (s : ℂ)).continuousAt
      (hne s hs)).continuousWithinAt
  · refine (norm_integral_le_of_norm_le hi.integrableOn
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => hb s hs)).trans ?_
    refine (setIntegral_le_integral hi (Eventually.of_forall fun s => ?_)).trans (le_of_eq ?_)
    · show 0 ≤ C * E * (y ^ n)⁻¹ * (y ^ 2 + (x + s) ^ 2)⁻¹
      positivity
    · rw [integral_const_mul, i2]; field_simp; ring

theorem em_left (h0 : 0 < t₀) (hT : t₀ ≤ T) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    em t₀ T (z + s) ≤ Real.exp (T * max 0 (-z.re)) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (z + (s : ℂ)).re = z.re + s := by simp
  have h2 := le_max_left 0 (-z.re); have h3 := le_max_right 0 (-z.re)
  have hT0 : 0 < T := h0.trans_le hT
  rw [h1]
  refine max_le ?_ ?_
  · calc -t₀ * (z.re + s) ≤ t₀ * (-z.re) := by nlinarith
      _ ≤ t₀ * max 0 (-z.re) := by gcongr
      _ ≤ _ := by gcongr
  · calc -T * (z.re + s) ≤ T * (-z.re) := by nlinarith
      _ ≤ _ := by gcongr

theorem em_right (h0 : 0 < t₀) (hT : t₀ ≤ T) {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 < s) :
    em t₀ T (z + s) ≤ Real.exp (-t₀ * z.re) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (z + (s : ℂ)).re = z.re + s := by simp
  rw [h1]
  exact max_le (by nlinarith) (by nlinarith)

theorem slit_add {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ} (hs : 0 ≤ s) : z + s ∈ slitPlane := by
  rcases hz with h | h
  · exact Or.inl (by simp; linarith)
  · exact Or.inr (by simpa using h)

theorem ray_integrable (hf : SmoothOn t₀ T f) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun s : ℝ => lap f (z + s) / (z + s)) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := SmoothOn.decay 1 hf
  by_cases h : z.im = 0
  · have hr : 0 < z.re := by rcases hz with h' | h'; exacts [h', absurd h h']
    refine (ray_bound (n := 0) hf hC hC0 (x := 0) (y := z.re) hr (fun s hs => ?_)
      fun s hs => em_right hf.pos hf.le hr.le hs).1
    rw [← normSq_eq_norm_sq, normSq_apply]; simp [h]; nlinarith
  · refine (ray_bound (n := 0) hf hC hC0 (x := z.re) (y := |z.im|) (abs_pos.2 h) (fun s hs => ?_)
      fun s hs => em_left hf.pos hf.le z hs).1
    rw [← normSq_eq_norm_sq, normSq_apply, sq_abs]; simp; nlinarith

theorem norm_lap_sub_one_le (hf : SmoothOn t₀ T f) (h1 : ∫ t, f t = 1) (h0 : ∀ t, 0 ≤ f t) (z : ℂ) :
    ‖lap f z - 1‖ ≤ T * Real.exp (T * max 0 (-z.re)) * ‖z‖ := by
  have hT0 : 0 < T := hf.pos.trans_le hf.le
  have e : lap f z - 1 = ∫ t : ℝ, (f t : ℂ) * (cexp (-z * t) - 1) := by
    simp_rw [mul_sub, mul_one]
    have i2 : Integrable fun t : ℝ => (f t : ℂ) := hf.integrable.ofReal
    rw [integral_sub (hf.integrable_lap z) i2, integral_complex_ofReal, h1]
    rfl
  rw [e]
  refine (norm_integral_le_of_norm_le (hf.integrable.mul_const
    (T * Real.exp (T * max 0 (-z.re)) * ‖z‖)) (Eventually.of_forall fun t => ?_)).trans
      (le_of_eq (by rw [integral_mul_const, h1, one_mul]))
  rw [norm_mul, norm_real, Real.norm_of_nonneg (h0 t)]
  by_cases ht : t ∈ Icc t₀ T
  · have ht0 : 0 ≤ t := hf.pos.le.trans ht.1
    gcongr
    · exact h0 t
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => cexp (s * (-z * t))) (f' := fun s => cexp (s * (-z * t)) * (-z * t))
      (C := T * Real.exp (T * max 0 (-z.re)) * ‖z‖) (fun s _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (-z * t)) (1 * (-z * t)) s :=
          ofRealCLM.hasDerivAt.mul_const (-z * (t : ℂ))
        simpa using h1.cexp.hasDerivWithinAt) fun s hs => by
        rw [norm_mul, Complex.norm_exp, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht0]
        have h3 : ((s : ℂ) * (-z * t)).re ≤ T * max 0 (-z.re) := by
          have : ((s : ℂ) * (-z * t)).re = s * t * (-z.re) := by simp; ring
          rw [this]
          calc s * t * (-z.re) ≤ s * t * max 0 (-z.re) := by
                have := hs.1; gcongr; exact le_max_right _ _
            _ ≤ 1 * T * max 0 (-z.re) := by
                gcongr
                · exact hs.2.le
                · exact ht.2
            _ = _ := by ring
        calc _ ≤ Real.exp (T * max 0 (-z.re)) * (‖z‖ * T) := by
              gcongr; exact ht.2
          _ = _ := by ring
    simpa using h2
  · rw [hf.supp t ht]; simp

/-- The primitive of `(J - 1)/z`. -/
theorem exists_prim (hf : SmoothOn t₀ T f) (h1 : ∫ t, f t = 1) (h0 : ∀ t, 0 ≤ f t) :
    ∃ h : ℂ → ℂ, h 0 = 0 ∧ (∀ z, z ≠ 0 → HasDerivAt h ((lap f z - 1) / z) z) ∧
      Differentiable ℂ h ∧ (∀ z, h (conj z) = conj (h z)) ∧
      ∀ z, ‖h z‖ ≤ T * ‖z‖ * Real.exp (T * max 0 (-z.re)) := by
  have hJ := hf.differentiable_lap
  have hT0 : 0 < T := hf.pos.trans_le hf.le
  have hJ0 : lap f 0 = 1 := by
    simp only [lap, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [integral_complex_ofReal, h1, ofReal_one]
  set g := dslope (lap f) 0
  have hg : Differentiable ℂ g := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]; exact hJ.differentiableOn
  have hg1 : ∀ z, z ≠ 0 → g z = (lap f z - 1) / z := fun z hz => by
    simp only [g]; rw [dslope_of_ne _ hz, slope_def_field, hJ0, sub_zero]
  obtain ⟨h', hh'⟩ := hg.isExactOn_univ
  set h : ℂ → ℂ := fun z => h' z - h' 0
  have hd : ∀ z, HasDerivAt h (g z) z := fun z => (hh' z (mem_univ z)).sub_const _
  have hd' : Differentiable ℂ h := fun z => (hd z).differentiableAt
  have hh0 : h 0 = 0 := by simp [h]
  have hbound : ∀ z, z ≠ 0 → ‖g z‖ ≤ T * Real.exp (T * max 0 (-z.re)) := by
    intro z hz
    rw [hg1 z hz, norm_div, div_le_iff₀ (norm_pos_iff.2 hz)]
    exact norm_lap_sub_one_le hf h1 h0 z
  refine ⟨h, hh0, fun z hz => by rw [← hg1 z hz]; exact hd z, hd', ?_, fun z => ?_⟩
  · -- symmetry
    have hs : ∀ z, HasDerivAt (fun z => conj (h (conj z)) - h z) 0 z := by
      intro z
      have h2 := (hd (conj z)).conj_conj
      rw [conj_conj] at h2
      have h3 : conj (g (conj z)) = g z := by
        rcases eq_or_ne z 0 with rfl | hz
        · have hcont : Continuous fun z => conj (g (conj z)) := by
            have := hg.continuous; fun_prop
          have : (fun z => conj (g (conj z))) = g := by
            refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont hg.continuous
              fun z hz => ?_
            have hz' : conj z ≠ 0 := by simpa using hz
            rw [hg1 _ hz', hg1 z hz, lap_conj]; simp
          exact congrFun this 0
        · have hz' : conj z ≠ 0 := by simpa using hz
          rw [hg1 _ hz', hg1 z hz, lap_conj]; simp
      rw [h3] at h2
      simpa [Function.comp_def] using h2.fun_sub (hd z)
    intro z
    have hc := is_const_of_deriv_eq_zero (fun z => (hs z).differentiableAt)
      (fun z => (hs z).deriv) (conj z) 0
    simp only [conj_conj, map_zero, hh0, sub_zero] at hc
    exact (sub_eq_zero.1 hc).symm
  · have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => h (s * z))
      (f' := fun s => g (s * z) * z) (C := T * ‖z‖ * Real.exp (T * max 0 (-z.re))) (fun s _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) (1 * z) s :=
          ofRealCLM.hasDerivAt.mul_const z
        have h3 := (hd (s * z)).comp s h1
        rw [one_mul] at h3
        exact h3.hasDerivWithinAt) fun s hs => by
        rcases eq_or_ne ((s : ℂ) * z) 0 with h3 | h3
        · have hgc : ‖g 0‖ ≤ T := by
            have hc : Tendsto (fun s : ℝ => ‖g s‖) (𝓝[>] 0) (𝓝 ‖g 0‖) := by
              have : Continuous fun s : ℝ => ‖g s‖ := by
                have := hg.continuous; fun_prop
              simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
            refine le_of_tendsto hc ?_
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hs' : 0 < s := hs
            have := hbound s (by exact_mod_cast hs'.ne')
            simpa [hs'.le] using this
          rw [h3, norm_mul]
          calc ‖g 0‖ * ‖z‖ ≤ T * ‖z‖ * 1 := by rw [mul_one]; gcongr
            _ ≤ _ := by
                gcongr
                exact Real.one_le_exp (by positivity)
        · rw [norm_mul]
          have h4 : max 0 (-((s : ℂ) * z).re) ≤ max 0 (-z.re) := by
            refine max_le (le_max_left _ _) ?_
            rw [re_ofReal_mul]
            calc -(s * z.re) = s * -z.re := by ring
              _ ≤ s * max 0 (-z.re) := by have := hs.1; gcongr; exact le_max_right _ _
              _ ≤ 1 * max 0 (-z.re) := by gcongr; exact hs.2.le
              _ = _ := one_mul _
          calc _ ≤ T * Real.exp (T * max 0 (-((s : ℂ) * z).re)) * ‖z‖ := by
                gcongr; exact hbound _ h3
            _ ≤ T * Real.exp (T * max 0 (-z.re)) * ‖z‖ := by gcongr
            _ = _ := by ring
    simpa [hh0] using h2

end ResonanceSets
