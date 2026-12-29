module

public import ResonanceSets.Cut

/-!
# Existence of the function `A`
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace ResonanceSets

variable {t₀ T : ℝ} {f : ℝ → ℝ}

/-- The logarithm of `A` tends to a constant along horizontal rays. -/
theorem exists_limit (hf : SmoothOn t₀ T f) {h : ℂ → ℂ}
    (hd : ∀ z, z ≠ 0 → HasDerivAt h ((lap f z - 1) / z) z) :
    ∃ L : ℂ, ∀ z ∈ slitPlane, cutLog f z = L + -(Complex.log z + h z) ∧
      Tendsto (fun s : ℝ => Complex.log (z + s) + h (z + s)) atTop (𝓝 L) := by
  set b : ℂ → ℂ := fun z => Complex.log z + h z
  have hb : ∀ z ∈ slitPlane, HasDerivAt b (lap f z / z) z := fun z hz => by
    have h0 := slitPlane_ne_zero hz
    refine ((Complex.hasDerivAt_log hz).add (hd z h0)).congr_deriv ?_
    field_simp; ring
  have hray : ∀ z ∈ slitPlane, ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun s : ℝ => b (z + s)) (lap f (z + s) / (z + s)) s := fun z hz s hs => by
    have h1 : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 s := ofRealCLM.hasDerivAt.const_add z
    simpa [Function.comp_def] using (hb _ (slit_add hz hs)).comp s h1
  have hlim : ∀ z ∈ slitPlane, ∃ L, Tendsto (fun s : ℝ => b (z + s)) atTop (𝓝 L) := fun z hz =>
    ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun s hs => hray z hz s (mem_Ioi.1 hs).le) (ray_integrable hf hz)⟩
  obtain ⟨L, hL⟩ := hlim 1 (by simp)
  -- the limit does not depend on the ray
  have hL' : ∀ z ∈ slitPlane, Tendsto (fun s : ℝ => b (z + s)) atTop (𝓝 L) := by
    intro z hz
    have hd0 : Tendsto (fun s : ℝ => b (z + s) - b (1 + s)) atTop (𝓝 0) := by
      obtain ⟨C, hC0, hC⟩ := SmoothOn.decay 0 hf
      have ht : Tendsto (fun s : ℝ => C * (min z.re 1 + s)⁻¹ * ‖z - 1‖) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (min z.re 1) tendsto_id)).const_mul C
        simpa using this.mul_const ‖z - 1‖
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [eventually_gt_atTop (-min z.re 1)] with s hs
      set r := min z.re 1 + s
      have hr : 0 < r := by simp only [r]; linarith
      have hconv : Convex ℝ {z : ℂ | r ≤ z.re} := convex_halfSpace_re_ge r
      have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := b)
        (f' := fun z => lap f z / z) (C := C * r⁻¹) (x := 1 + (s : ℂ)) (y := z + (s : ℂ))
        (fun w hw => (hb w (Or.inl (hr.trans_le hw))).hasDerivWithinAt) (fun w hw => ?_)
        (by simp [r]) (by simp [r])
      · rw [show z + (s : ℂ) - (1 + s) = z - 1 by ring] at this
        exact this
      · have hw' : r ≤ w.re := hw
        have h1 : ‖lap f w‖ ≤ C := by
          have h2 := hC w
          rw [pow_zero, one_mul] at h2
          refine h2.trans (mul_le_of_le_one_right hC0 ?_)
          rw [em, Real.exp_le_one_iff]
          have := hf.pos; have := hf.le
          exact max_le (by nlinarith) (by nlinarith)
        have h2 : r ≤ ‖w‖ := hw'.trans (re_le_norm w)
        rw [norm_div, div_eq_mul_inv]
        gcongr
    simpa using hd0.add hL
  refine ⟨L, fun z hz => ⟨?_, hL' z hz⟩⟩
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := fun s : ℝ => b (z + s))
    (hray z hz 0 le_rfl).continuousAt.continuousWithinAt
    (fun s hs => hray z hz s (mem_Ioi.1 hs).le) (ray_integrable hf hz) (hL' z hz)
  unfold cutLog
  rw [h1, ofReal_zero, add_zero]; simp only [b]; ring

/-- **Lemma 6.1.** For every `T > 0` there is a function `A` with the required properties. -/
theorem exists_cut {T : ℝ} (hT : 0 < T) : ∃ (t₀ : ℝ) (A h a : ℂ → ℂ), Cut t₀ T A h a := by
  obtain ⟨f, hf, h0, h1⟩ := exists_kernel hT
  obtain ⟨h, hh0, hd, hdiff, hsym, hgr⟩ := exists_prim hf h1 h0
  obtain ⟨L, hL⟩ := exists_limit hf hd
  have hLr : conj L = L := by
    have h2 := (hL 1 (by simp)).2
    refine tendsto_nhds_unique ((continuous_conj.tendsto L).comp h2) (h2.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with s hs
    have e : (1 : ℂ) + s = ((1 + s : ℝ) : ℂ) := by push_cast; rfl
    simp only [Function.comp_apply]
    rw [e, map_add, ← hsym, conj_ofReal, ← ofReal_log (by linarith), conj_ofReal]
  have hform : ∀ z, (fun z => z * cexp (h z - L)) z = z * cexp (h z - L) := fun z => rfl
  refine ⟨T / 4, fun z => z * cexp (h z - L), fun z => h z - L, cutLog f, hf.pos, hf.le,
    hdiff.sub_const L, hform, fun z => by rw [hsym, map_sub, hLr], ⟨T + ‖L‖, by positivity,
    fun z => ?_⟩, fun z hz => ?_, ?_,
    cutLog_conj f, fun n hn => ?_, fun n hn => ?_⟩
  · have h2 : 1 ≤ Real.exp (T * max 0 (-z.re)) := Real.one_le_exp (by positivity)
    have h3 := norm_nonneg z
    have h4 := norm_nonneg L
    calc ‖h z - L‖ ≤ T * ‖z‖ * Real.exp (T * max 0 (-z.re)) + ‖L‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact hgr z)
      _ ≤ T * ‖z‖ * Real.exp (T * max 0 (-z.re)) + ‖L‖ * Real.exp (T * max 0 (-z.re)) := by
          gcongr; exact le_mul_of_one_le_right h4 h2
      _ = (T * ‖z‖ + ‖L‖) * Real.exp (T * max 0 (-z.re)) := by ring
      _ ≤ _ := by gcongr; nlinarith
  · rw [(hL z hz).1, neg_add, neg_neg, ← add_assoc, add_comm (-L), add_assoc, Complex.exp_add,
      Complex.exp_log (slitPlane_ne_zero hz)]
    congr 2; ring
  · exact DifferentiableOn.congr (fun z hz => (((Complex.hasDerivAt_log hz).differentiableAt.add
      (hdiff z)).neg.const_add L).differentiableWithinAt) fun z hz => (hL z hz).1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨C, hC0, hC⟩ := SmoothOn.decay (m + 1) hf
    refine ⟨C * Real.pi, by positivity, fun z hz => ?_⟩
    refine (ray_bound hf hC hC0 (x := z.re) (y := |z.im|) (abs_pos.2 hz) (fun s hs => ?_)
      fun s hs => em_left hf.pos hf.le z hs).2
    rw [← normSq_eq_norm_sq, normSq_apply, sq_abs]; simp; nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨C, hC0, hC⟩ := SmoothOn.decay (m + 1) hf
    refine ⟨C * Real.pi, by positivity, fun z hz => ?_⟩
    have hz0 : 0 < ‖z‖ := hz.trans_le (re_le_norm z)
    refine (ray_bound hf hC hC0 (x := 0) hz0 (fun s hs => ?_)
      fun s hs => em_right hf.pos hf.le hz.le hs).2
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; nlinarith

end ResonanceSets
