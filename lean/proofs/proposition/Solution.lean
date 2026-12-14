import Target
import OAI.NumberTheory.PowerFree.Main

-- The density proof adapts OpenAI math at commit adc7f1241b42e322a6451854ab7e4b4c146bf78a under Apache License 2.0.

open Polynomial

noncomputable def quarticPlusTwo : Polynomial ℤ := X ^ 4 + C 2

theorem quarticPlusTwo_degree : quarticPlusTwo.natDegree = 4 :=
  natDegree_X_pow_add_C

theorem quarticPlusTwo_irreducible :
    Irreducible (quarticPlusTwo.map (Int.castRingHom ℚ)) := by
  have hm : quarticPlusTwo.Monic :=
    monic_X_pow_add_C (2 : ℤ) (by decide)
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  have hp : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  refine irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime hp)
    ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hn4 : n < 4 := by
      rw [degree_eq_natDegree hm.ne_zero, quarticPlusTwo_degree] at hn
      exact WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    have hn4' : n ≠ 4 := by omega
    by_cases hn0 : n = 0
    · subst n
      simp [quarticPlusTwo, coeff_add, coeff_X_pow]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      change 2 ∣ ((X : Polynomial ℤ) ^ 4 + 2).coeff (k + 1)
      simp [coeff_add, coeff_X_pow, hn4', coeff_ofNat_succ]
  · rw [degree_eq_natDegree hm.ne_zero, quarticPlusTwo_degree]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have h0 : quarticPlusTwo.coeff 0 = 2 := by
      simp [quarticPlusTwo, coeff_add, coeff_X_pow]
    rw [h0]
    decide

theorem quarticPlusTwo_local_roots (p : ℕ) (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter
      (fun a : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ quarticPlusTwo.eval (a : ℤ))).card <
      p ^ 2 := by
  let S := Finset.range (p ^ 2)
  let T := S.filter fun a : ℕ => ((p ^ 2 : ℕ) : ℤ) ∣ quarticPlusTwo.eval (a : ℤ)
  have hle : T ⊆ S := Finset.filter_subset _ _
  have h0 : 0 ∈ S := Finset.mem_range.mpr (pow_pos hp.pos _)
  have hno : 0 ∉ T := by
    intro h
    have hd : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) := by
      simpa [quarticPlusTwo] using (Finset.mem_filter.mp h).2
    have hd' : p ^ 2 ∣ 2 := by exact_mod_cast hd
    have hsmall := Nat.le_of_dvd (by decide : 0 < 2) hd'
    nlinarith [hp.two_le]
  have hlt : T ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h => hno (h.symm ▸ h0)⟩
  simpa [T, S] using Finset.card_lt_card hlt

theorem quarticPlusTwo_squarefree_of_powerfree (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ quarticPlusTwo.eval (n : ℤ)) :
    Squarefree (n ^ 4 + 2) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  apply h p hp
  have hd' : p ^ 2 ∣ n ^ 4 + 2 := by simpa [pow_two] using hd
  have hc : ((p ^ 2 : ℕ) : ℤ) ∣ ((n ^ 4 + 2 : ℕ) : ℤ) := by exact_mod_cast hd'
  simpa [quarticPlusTwo] using hc

open Filter Asymptotics OAI.QuarticPowerFree
open scoped Topology

theorem indices_infinite_of_positive_density {f : Polynomial ℤ} {k : ℕ}
    (h : DensityStatement f k) : {n : ℕ | PowerFree k (f.eval (n : ℤ))}.Infinite := by
  classical
  intro hfinite
  let S := hfinite.toFinset
  have hc : ∀ X : ℝ, count f k X ≤ S.card := by
    intro X
    apply Finset.card_le_card
    intro n hn
    exact (Set.Finite.mem_toFinset hfinite).mpr (Finset.mem_filter.mp hn).2
  have hpositive := h.2.1
  let c := densityConstant f k
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h.2.2.bound (half_pos hpositive))
  let X : ℝ := max Y (2 * (S.card + 1) / c)
  have hX : 2 * (S.card + 1) / c ≤ X := le_max_right _ _
  have hX0 : 0 ≤ X :=
    (div_nonneg (by positivity) hpositive.le : 0 ≤ 2 * (S.card + 1) / c).trans hX
  have hbound := hY X (le_max_left _ _)
  change ‖(count f k X : ℝ) - c * X‖ ≤ (c / 2) * ‖X‖ at hbound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hX0] at hbound
  have hlower := (abs_le.mp hbound).1
  have hlarge := (div_le_iff₀ hpositive).mp hX
  have hcard : (count f k X : ℝ) ≤ S.card := by exact_mod_cast hc X
  nlinarith


theorem wishpool_solution : wishpool_target_prop := by
  have localAdmissible : LocallyAdmissible quarticPlusTwo (quarticPlusTwo.natDegree - 2) := by
    intro p hp
    simpa [quarticPlusTwo_degree, rho] using quarticPlusTwo_local_roots p hp
  have h := density_ge_four quarticPlusTwo quarticPlusTwo_irreducible
    (by rw [quarticPlusTwo_degree]) localAdmissible
  rw [quarticPlusTwo_degree] at h
  exact (indices_infinite_of_positive_density h).mono fun n hn =>
    quarticPlusTwo_squarefree_of_powerfree n hn
