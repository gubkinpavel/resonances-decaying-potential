module

public import ResonanceSets.Eigenvalues

/-!
# Necessary conditions on the resonance set

The multiset of nonzero zeros of `w` is symmetric about the imaginary axis and finite in every
half-plane `Im k ≥ -Y`. This is the necessity of the two conditions in Theorem 1.1.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open MeasureTheory Filter Topology Complex Set

namespace ResonanceSets

/-- An entire function that is not identically zero has finitely many zeros in a compact set. -/
theorem finite_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : {z ∈ K | f z = 0}.Finite := by
  by_contra h
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK (fun z hz => hz.1)
  have h1 : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  refine h0 (h1.eq_of_frequently_eq (g := 0) (fun _ _ => analyticAt_const) (z₀ := z) ?_)
  exact (accPt_iff_frequently_nhdsNE.1 hz).mono fun w hw => hw.2

/-- The order of a zero is preserved by the symmetry `f(-conj z) = conj (f z)`. -/
theorem analyticOrderAt_symm {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ z, f (-conj z) = conj (f z)) (z : ℂ) :
    analyticOrderAt f (-conj z) = analyticOrderAt f z := by
  have hle : ∀ z, analyticOrderAt f z ≤ analyticOrderAt f (-conj z) := by
    intro z
    refine ENat.forall_natCast_le_iff_le.1 fun n hn => ?_
    rw [natCast_le_analyticOrderAt (hf.analyticAt _)] at hn ⊢
    obtain ⟨g, hg, hgf⟩ := hn
    have hc : Continuous fun w : ℂ => -conj w := by fun_prop
    have ht : Tendsto (fun w : ℂ => -conj w) (𝓝 (-conj z)) (𝓝 z) := by
      simpa using hc.tendsto (-conj z)
    refine ⟨fun w => (-1) ^ n * conj (g (-conj w)), ?_, ?_⟩
    · have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := hg.eventually_analyticAt.mono
        fun w hw => hw.differentiableAt
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [ht.eventually h1] with w hw
      refine DifferentiableAt.const_mul ?_ _
      have h2 : DifferentiableAt ℂ (fun w => g (-w)) (conj w) :=
        DifferentiableAt.comp (conj w) hw differentiable_neg.differentiableAt
      have h3 := h2.conj_conj
      simpa [Function.comp_def] using h3
    · filter_upwards [ht.eventually hgf] with w hw
      have h1 : f w = conj (f (-conj w)) := by rw [h]; simp
      rw [h1, hw]
      simp only [smul_eq_mul, map_mul, map_pow, map_sub, map_neg, conj_conj]
      rw [← mul_assoc, ← mul_pow]
      congr 2; ring
  refine le_antisymm ?_ (hle z)
  simpa using hle (-conj z)

variable {V : ℝ → ℝ} {S : ℂ → ℕ}

theorem hasResonanceSet_iff (hV : EM V) : HasResonanceSet V S ↔
    S 0 = 0 ∧ ∀ k ≠ 0, analyticOrderAt (wJ (cpx V)) k = S k := by
  rw [HasResonanceSet]
  simp only [resonanceMult, jostFunction_eq hV]
  constructor
  · intro h
    refine ⟨by simpa using (h 0).symm, fun k hk => by simpa [hk] using h k⟩
  · rintro ⟨h0, h⟩ k
    by_cases hk : k = 0
    · simp [hk, h0]
    · simpa [hk] using h k hk

theorem wJ_ne_zero_fun (hV : EM V) : wJ (cpx V) ≠ 0 := fun h =>
  wJ_ne_zero hV (u := 1) one_ne_zero (by rw [h]; rfl)

/-- Finitely many zeros of `w` lie in each half-plane `Im k ≥ -Y`. -/
theorem finite_zeros_wJ (hV : EM V) (Y : ℝ) : {k : ℂ | wJ (cpx V) k = 0 ∧ -Y ≤ k.im}.Finite := by
  obtain ⟨C, hC⟩ := norm_cD_sub_one_le hV.ofReal Y
  refine (finite_zeros (differentiable_wJ hV.ofReal) (wJ_ne_zero_fun hV)
    (isCompact_closedBall 0 (max 1 C))).subset fun k hk => ⟨?_, hk.1⟩
  rw [mem_closedBall_zero_iff]
  by_contra h
  rw [not_le, max_lt_iff] at h
  have := hC k h.1.le hk.2
  rw [cD, hk.1, zero_div, zero_sub, norm_neg, norm_one, le_div_iff₀ (by linarith)] at this
  linarith

theorem HasResonanceSet.wJ_eq_zero (hV : EM V) (h : HasResonanceSet V S) {k : ℂ} (hk : S k ≠ 0) :
    wJ (cpx V) k = 0 := by
  obtain ⟨h0, h1⟩ := (hasResonanceSet_iff hV).1 h
  have hk0 : k ≠ 0 := by rintro rfl; exact hk h0
  refine apply_eq_zero_of_analyticOrderAt_ne_zero ?_
  rw [h1 k hk0]; exact_mod_cast hk

/-- The necessity in Theorem 1.1. -/
theorem HasResonanceSet.admissible (hV : EM V) (h : HasResonanceSet V S) : Admissible S := by
  constructor
  · intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have h1 := ((hasResonanceSet_iff hV).1 h).2
    have h2 := analyticOrderAt_symm (differentiable_wJ hV.ofReal) (wJ_conj V) z
    rw [h1 z hz, h1 _ (by simpa using hz)] at h2
    exact_mod_cast h2
  · intro N
    exact (finite_zeros_wJ hV N).subset fun k hk => ⟨h.wJ_eq_zero hV hk.1, hk.2.le⟩

end ResonanceSets
