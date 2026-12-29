module

public import ResonanceSets.ParityNec

/-!
# Necessity in Theorem 8.1 and Corollary 8.2
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate
open Filter Topology Complex Set

namespace ResonanceSets

variable {w b : ℂ → ℂ} {K : Finset ℝ} {S : ℂ → ℕ} {V : ℝ → ℝ} {ε : ℤ}

/-- The scattering data of a potential with a given resonance set. -/
theorem scatData_of_resonanceSet (hV : EM V) (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ)
    (h : HasResonanceSet V (addEigen S K)) : ScatData (wJ (cpx V)) (bJ (cpx V)) K := by
  obtain ⟨K', h1, h2⟩ := exists_scatData hV
  have h3 := ((hasResonanceSet_iff hV).1 h).2
  have : K' = K := by
    ext κ
    rw [h1]
    refine ⟨fun h4 => ?_, fun h4 => ⟨hpos κ h4, ?_⟩⟩
    · by_contra h5
      have h6 := h3 (κ * I) (by simpa using h4.1.ne')
      have h7 : S (κ * I) = 0 := by
        by_contra h7; have := hS _ h7; simp at this; linarith [h4.1]
      have h8 : addEigen S K (κ * I) = 0 := by simp [addEigen, h7, h5]
      rw [h8, Nat.cast_zero,
        ((differentiable_wJ hV.ofReal).analyticAt _).analyticOrderAt_eq_zero] at h6
      exact h6 h4.2
    · by_contra h5
      have h6 := h3 (κ * I) (by simpa using (hpos κ h4).ne')
      rw [((differentiable_wJ hV.ofReal).analyticAt _).analyticOrderAt_eq_zero.2 h5] at h6
      have h8 : addEigen S K (κ * I) ≠ 0 := by simp [addEigen, h4]
      exact h8 (by exact_mod_cast h6.symm)
  rwa [← this]

/-- **Theorem 8.1**, necessity of the parity condition. -/
theorem parity_necessary (hV : EM V) (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ)
    (hε : ε = 1 ∨ ε = -1) (h : HasResonanceSet V (addEigen S K))
    (h0 : jostFunction V 0 = 0 ↔ ε = 1) : ParityCondition S K ε := by
  intro κ' hκ' κ hκ hlt hn
  have hd := scatData_of_resonanceSet hV hS hpos h
  have hord := ((hasResonanceSet_iff hV).1 h).2
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := hd.exists_gap_zero hκ' hκ hlt hn
  have hy : 0 < y := (hpos κ' hκ').trans h1
  rw [jostFunction_eq hV] at h0
  have h6 := count_axis hd hS hord hε h0 hy h3 h4
  refine ⟨y, h1, h2, ?_, ?_⟩
  · have h7 := hord (-(y * I)) (by simpa using hy.ne')
    rw [((differentiable_wJ hV.ofReal).analyticAt _).analyticOrderAt_eq_zero.2 h4] at h7
    have h8 : addEigen S K (-(y * I)) = 0 := by exact_mod_cast h7.symm
    unfold addEigen at h8; omega
  · have h7 : 0 < (ε : ℝ) * (-1) ^ axisCount S K y := by
      by_contra h8
      exact absurd h6 (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h8) h5.le))
    have h8 : 0 < ε * (-1) ^ axisCount S K y := by exact_mod_cast h7
    rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (axisCount S K y) with h9 | h9 <;>
      simp [h9] at h8 ⊢

theorem admissible_of_addEigen (hpos : ∀ κ ∈ K, 0 < κ) (hS : InLowerHalfPlane S)
    (h : Admissible (addEigen S K)) : Admissible S := by
  have hlow : ∀ z : ℂ, z.im < 0 → addEigen S K z = S z := fun z hz => by
    have : ¬ (z.re = 0 ∧ z.im ∈ K) := fun h1 => by linarith [hpos _ h1.2]
    simp [addEigen, this]
  refine ⟨fun z => ?_, fun N => (h.2 N).subset fun z hz => ⟨?_, hz.2⟩⟩
  · by_cases hz : z.im < 0
    · rw [← hlow z hz, ← hlow (-conj z) (by simpa using hz), h.1]
    · have h1 : ∀ z : ℂ, ¬ z.im < 0 → S z = 0 := fun z hz => by
        by_contra h2; exact hz (hS z h2)
      rw [h1 z hz, h1 _ (by simpa using hz)]
  · rw [hlow z (hS z hz.1)]; exact hz.1

/-- **Theorem 8.1**, criterion. -/
theorem eigen_iff_main (hS : InLowerHalfPlane S) (hpos : ∀ κ ∈ K, 0 < κ)
    (hε : ε = 1 ∨ ε = -1) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ HasResonanceSet V (addEigen S K) ∧
      (jostFunction V 0 = 0 ↔ ε = 1)) ↔ Admissible S ∧ ParityCondition S K ε := by
  constructor
  · rintro ⟨V, h1, h2, h3⟩
    exact ⟨admissible_of_addEigen hpos hS (h2.admissible h1.em),
      parity_necessary h1.em hS hpos hε h2 h3⟩
  · rintro ⟨hA, hp⟩
    obtain ⟨c₀, V, -, h⟩ := exists_potentials hS hA hpos hε hp
    obtain ⟨-, -, h1, h2, h3⟩ := h c₀ self_mem_Ici
    exact ⟨V c₀, h1, h2, h3⟩

/-- **Corollary 8.2**, second part. -/
theorem two_eigenvalues_main {κ₁ κ₂ : ℝ} (h₂ : 0 < κ₂) (h₂₁ : κ₂ < κ₁) :
    (∃ V : ℝ → ℝ, SuperexpDecreasing V ∧ HasResonanceSet V (addEigen 0 {κ₁, κ₂})) ∧
    ∀ V : ℝ → ℝ, SuperexpDecreasing V → HasResonanceSet V (addEigen 0 {κ₁, κ₂}) →
      jostFunction V 0 ≠ 0 := by
  have hpos : ∀ κ ∈ ({κ₁, κ₂} : Finset ℝ), 0 < κ := by
    intro κ hκ
    rcases Finset.mem_insert.1 hκ with rfl | hκ
    · linarith
    · rw [Finset.mem_singleton.1 hκ]; exact h₂
  have hS : InLowerHalfPlane (0 : ℂ → ℕ) := fun _ h => absurd rfl h
  have hcount : ∀ y, κ₂ < y → y < κ₁ → axisCount 0 {κ₁, κ₂} y = 1 := fun y h1 h2 => by
    have : ({κ₁, κ₂} : Finset ℝ).filter (· < y) = {κ₂} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h3⟩
        · exact absurd h3 (not_lt.2 h2.le)
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, h1⟩
    simp [axisCount, this]
  constructor
  · obtain ⟨V, h1, h2, -⟩ := (eigen_iff_main (ε := -1) hS hpos (Or.inr rfl)).2
      ⟨⟨fun _ => rfl, fun N => by simp⟩, fun κ' hκ' κ hκ hlt _ => by
        have h3 : κ' = κ₂ ∧ κ = κ₁ := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hκ hκ'
          constructor
          · rcases hκ' with h3 | h3
            · rcases hκ with h4 | h4 <;> linarith
            · exact h3
          · rcases hκ with h4 | h4
            · exact h4
            · rcases hκ' with h3 | h3 <;> linarith
        obtain ⟨rfl, rfl⟩ := h3
        refine ⟨(κ' + κ) / 2, by linarith, by linarith, rfl, ?_⟩
        rw [hcount _ (by linarith) (by linarith)]; norm_num⟩
    exact ⟨V, h1, h2⟩
  · intro V h1 h2 h0
    obtain ⟨y, h3, h4, -, h5⟩ := parity_necessary (ε := 1) h1.em hS hpos (Or.inl rfl) h2
      (by simp [h0]) κ₂ (by simp) κ₁ (by simp) h₂₁ fun t ht h3 => by
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact lt_irrefl _ h3.2
        · rw [Finset.mem_singleton.1 ht] at h3; exact lt_irrefl _ h3.1
    rw [hcount y h3 h4] at h5
    norm_num at h5

/-- **Corollary 8.2**, first part. -/
theorem exists_odd_main (hV : EM V) {κ₁ κ₂ κ₃ : ℝ} (h₃ : 0 < κ₃) (h₃₂ : κ₃ < κ₂) (h₂₁ : κ₂ < κ₁)
    (h₁ : IsEigenvalue V (-κ₁ ^ 2)) (h₂ : IsEigenvalue V (-κ₂ ^ 2))
    (h₃' : IsEigenvalue V (-κ₃ ^ 2)) :
    ∃ β : ℝ, κ₃ < β ∧ β < κ₁ ∧ Odd (resonanceMult V (-(β * I))).toNat := by
  classical
  obtain ⟨K, hK, hd⟩ := exists_scatData hV
  have mem : ∀ κ : ℝ, 0 < κ → IsEigenvalue V (-κ ^ 2) → κ ∈ K := fun κ h0 h => by
    obtain ⟨κ', h1, h2, h3⟩ := (isEigenvalue_iff' hV _).1 h
    have : κ = κ' := by
      have h4 : κ ^ 2 = κ' ^ 2 := by linarith
      exact (sq_eq_sq₀ h0.le h1.le).1 h4
    rw [hK, this, ← jostFunction_eq hV]; exact ⟨h1, h3⟩
  have m1 := mem κ₁ (by linarith) h₁
  have m2 := mem κ₂ (by linarith) h₂
  have m3 := mem κ₃ h₃ h₃'
  -- neighbours of `κ₂`
  have ne1 : (K.filter (κ₂ < ·)).Nonempty := ⟨κ₁, Finset.mem_filter.2 ⟨m1, h₂₁⟩⟩
  have ne3 : (K.filter (· < κ₂)).Nonempty := ⟨κ₃, Finset.mem_filter.2 ⟨m3, h₃₂⟩⟩
  set c := (K.filter (κ₂ < ·)).min' ne1
  set a := (K.filter (· < κ₂)).max' ne3
  obtain ⟨hcK, hc⟩ := Finset.mem_filter.1 (Finset.min'_mem _ ne1)
  obtain ⟨haK, ha⟩ := Finset.mem_filter.1 (Finset.max'_mem _ ne3)
  have hc1 : c ≤ κ₁ := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨m1, h₂₁⟩)
  have ha3 : κ₃ ≤ a := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨m3, h₃₂⟩)
  have hup : ∀ t ∈ K, κ₂ < t → c ≤ t := fun t h4 h5 =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h4, h5⟩)
  have hdn : ∀ t ∈ K, t < κ₂ → t ≤ a := fun t h4 h5 =>
    Finset.le_max' _ _ (Finset.mem_filter.2 ⟨h4, h5⟩)
  obtain ⟨y₁, p1, p2, p3, p4, p5⟩ := hd.exists_gap_zero haK m2 ha fun t ht h =>
    absurd (hdn t ht h.2) (not_le.2 h.1)
  obtain ⟨y₂, q1, q2, q3, q4, q5⟩ := hd.exists_gap_zero m2 hcK hc fun t ht h =>
    absurd (hup t ht h.1) (not_le.2 h.2)
  have hy12 : y₁ ≤ y₂ := by linarith
  have hq : EM (cpx V) := hV.ofReal
  have dw := differentiable_wJ hq
  -- the only zero of `w` between `iy₁` and `iy₂` is `iκ₂`
  have hz : ∀ t : ℝ, t ∈ Icc y₁ y₂ → wJ (cpx V) (t * I) = 0 → t = κ₂ := fun t ht h0 => by
    have h4 : t ∈ K := (hK t).2 ⟨by linarith [ht.1], h0⟩
    rcases lt_trichotomy t κ₂ with h5 | h5 | h5
    · have := hdn t h4 h5; linarith [ht.1]
    · exact h5
    · have := hup t h4 h5; linarith [ht.2]
  have hsimple : analyticOrderAt (wJ (cpx V)) (κ₂ * I) = 1 := by
    have h4 := (hd.eig' m2).2
    have h0 := (hd.eig κ₂ m2).1
    obtain ⟨g, dg, e⟩ := exists_div_linear dw h0
    have h5 : deriv (wJ (cpx V)) (κ₂ * I) = g (κ₂ * I) := by
      have h6 := (((hasDerivAt_id (κ₂ * I : ℂ)).sub_const (κ₂ * I)).mul (dg _).hasDerivAt).deriv
      have h7 : wJ (cpx V) = (fun x => id x - κ₂ * I) * g := funext fun k => (e k).symm
      rw [h7, h6]; simp
    have := (dw.analyticAt (κ₂ * I)).analyticOrderAt_eq_natCast (n := 1)
    rw [Nat.cast_one] at this
    exact this.2 ⟨g, dg.analyticAt _, by rwa [← h5], Eventually.of_forall fun k => by simp [e]⟩
  have s1 := sign_axis dw hd.symw hd.order_ne_top {κ₂} hy12
    (fun t ht h0 => Finset.mem_singleton.2 (hz t ht h0)) p3 q3
  rw [Finset.sum_filter, Finset.sum_singleton, ite_eq_left ⟨p2, q1⟩, hsimple] at s1
  -- the zeros between `-iy₂` and `-iy₁`
  have hfin : {t : ℝ | t ∈ Icc (-y₂) (-y₁) ∧ wJ (cpx V) (t * I) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t : ℝ => (t : ℂ) * I)
      ((finite_zeros_wJ hV y₂).subset ?_) fun a _ b _ h => by simpa using h
    rintro _ ⟨t, ⟨h3, h4⟩, rfl⟩
    exact ⟨h4, by simpa using h3.1⟩
  have en : ∀ y : ℝ, ((-y : ℝ) : ℂ) * I = -(y * I) := fun y => by push_cast; ring
  have s2 := sign_axis dw hd.symw hd.order_ne_top hfin.toFinset (y₁ := -y₂) (y₂ := -y₁)
    (by linarith) (fun t ht h0 => by simpa using ⟨ht, h0⟩) (by rwa [en]) (by rwa [en])
  rw [en, en] at s2
  by_contra hcon
  push Not at hcon
  have heven : Even (∑ t ∈ hfin.toFinset with t ∈ Ioo (-y₂) (-y₁),
      (analyticOrderAt (wJ (cpx V)) (t * I)).toNat) := by
    refine Finset.even_sum _ fun t ht => ?_
    have h4 := (Finset.mem_filter.1 ht).2
    have h5 := hcon (-t) (by linarith [h4.2]) (by linarith [h4.1])
    have h6 : -(((-t : ℝ) : ℂ) * I) = t * I := by push_cast; ring
    have h7 : (t : ℂ) * I ≠ 0 := by
      have : t ≠ 0 := by linarith [h4.2]
      simpa using this
    rw [h6, resonanceMult, ite_eq_right h7, jostFunction_eq hV] at h5
    exact h5
  rw [heven.neg_one_pow, one_mul] at s2
  simp only [ENat.toNat_one, pow_one] at s1
  nlinarith [mul_pos_of_neg_of_neg p5 q5]

end ResonanceSets
