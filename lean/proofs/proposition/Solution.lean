import Mathlib
import Target
import OAI.NumberTheory.PowerFree.Main

open Filter Asymptotics
open scoped Topology

theorem positiveCountAsymptotic_isInfinite (A : Set Nat) (δ : ℝ) (hδ : 0 < δ)
    (h : (fun X : ℝ => ((A ∩ Set.Icc 1 ⌊X⌋₊).ncard : ℝ) - δ * X) =o[atTop]
      (fun X : ℝ => X)) : A.Infinite := by
  intro hfin
  have hev := h.bound (c := δ / 2) (by positivity : 0 < δ / 2)
  have hlarge := eventually_ge_atTop (2 * ((A.ncard : ℝ) + 1) / δ)
  obtain ⟨X,hX,hlen⟩ := (hev.and hlarge).exists
  have hXge : 0 ≤ X := (by positivity : 0 ≤ 2 * ((A.ncard : ℝ) + 1) / δ).trans hlen
  have hupper : ((A ∩ Set.Icc 1 ⌊X⌋₊).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hfin
  have hlen' := (div_le_iff₀ hδ).mp hlen
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hXge] at hX
  have hlower := (abs_le.mp hX).1
  nlinarith


open OAI.QuarticPowerFree

theorem erdos978LocallyAdmissible (f : Polynomial Int) (k : Nat)
    (h : ∀ p : Nat, p.Prime → ∃ n : Nat, ¬ (p : Int) ^ k ∣ f.eval (n : Int)) :
    LocallyAdmissible f k := by
  classical
  intro p hp
  obtain ⟨n,hn⟩ := h p hp
  let q := p ^ k
  let r := n % q
  have hq : 0 < q := pow_pos hp.pos _
  have hr : r < q := Nat.mod_lt n hq
  have hd : (q : Int) ∣ (n : Int) - (r : Int) := by
    rw [← Nat.cast_sub (Nat.mod_le n q)]
    exact Int.natCast_dvd.mpr (Nat.dvd_sub_mod n)
  have hnot : ¬ (q : Int) ∣ f.eval (r : Int) := by
    intro he
    have hh := dvd_trans hd (Polynomial.sub_dvd_eval_sub (n : Int) (r : Int) f)
    have hsum := dvd_add hh he
    apply hn
    simpa only [sub_add_cancel, q, Nat.cast_pow] using hsum
  change ((Finset.range q).filter fun a : Nat => (q : Int) ∣ f.eval (a : Int)).card < q
  have hlt : ((Finset.range q).filter fun a : Nat => (q : Int) ∣ f.eval (a : Int)).card <
      (Finset.range q).card := by
    apply lt_of_le_of_ne (Finset.card_filter_le ..)
    intro he
    have hf := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) he.ge
    have hm : r ∈ (Finset.range q).filter (fun a : Nat => (q : Int) ∣ f.eval (a : Int)) := by
      rw [hf]
      exact Finset.mem_range.mpr hr
    exact hnot (Finset.mem_filter.mp hm).2
  simpa only [Finset.card_range] using hlt

theorem erdos978CountEq (f : Polynomial Int) (k : Nat) (X : ℝ) :
    count f k X =
      ({n : Nat | ∀ p : Nat, p.Prime → ¬ (p : Int) ^ k ∣ f.eval (n : Int)} ∩
        Set.Icc 1 ⌊X⌋₊).ncard := by
  classical
  unfold count
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, PowerFree]
  tauto

noncomputable def erdosQuartic : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.C 2

theorem erdosQuarticMonic : erdosQuartic.Monic := by
  unfold erdosQuartic
  apply (Polynomial.monic_X_pow 4).add_of_left
  rw [Polynomial.degree_X_pow]
  exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)

theorem erdosQuarticDegree : erdosQuartic.natDegree = 4 := by
  rw [erdosQuartic, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · simp
  · rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)

theorem erdosQuarticIrreducible :
    Irreducible (erdosQuartic.map (Int.castRingHom ℚ)) := by
  have hprime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    erdosQuarticMonic.isPrimitive).mp
  apply Polynomial.irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime)
  · rw [erdosQuarticMonic.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    have hlt : n < 4 := by
      rw [Polynomial.degree_eq_natDegree erdosQuarticMonic.ne_zero, erdosQuarticDegree] at hn
      exact WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    have hn4 : n ≠ 4 := by omega
    simp only [erdosQuartic, Polynomial.coeff_add, Polynomial.coeff_X_pow, hn4, ite_false,
      zero_add, Polynomial.coeff_C]
    split <;> norm_num
  · exact Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [erdosQuarticDegree]; decide)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [erdosQuartic, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  · exact erdosQuarticMonic.isPrimitive

theorem erdosQuarticLocal : LocallyAdmissible erdosQuartic 2 := by
  apply erdos978LocallyAdmissible
  intro p hp
  refine ⟨0, ?_⟩
  have hsize : 2 < p ^ 2 := by nlinarith [hp.two_le]
  intro hd
  have hd' : p ^ 2 ∣ 2 := Int.natCast_dvd.mp (by
    simpa [erdosQuartic, Nat.cast_pow] using hd : (↑(p ^ 2) : ℤ) ∣ (↑(2 : ℕ) : ℤ))
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hsize) hd'

theorem erdosQuarticFromDensity
    (density : DensityStatement erdosQuartic (erdosQuartic.natDegree - 2)) :
    wishpool_target_prop := by
  rw [erdosQuarticDegree] at density
  obtain ⟨_, hpos, hcount⟩ := density
  simp_rw [erdos978CountEq] at hcount
  let powerFreeInputs : Set ℕ :=
    {n | ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ (4 - 2) ∣ erdosQuartic.eval (n : ℤ)}
  have infiniteInputs : powerFreeInputs.Infinite :=
    positiveCountAsymptotic_isInfinite powerFreeInputs _ hpos hcount
  apply infiniteInputs.mono
  intro n hn
  change (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ (4 - 2) ∣ erdosQuartic.eval (n : ℤ)) at hn
  exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdiv =>
    hn p hp (by
      have hd : ((p * p : ℕ) : ℤ) ∣ ((n ^ 4 + 2 : ℕ) : ℤ) := Int.natCast_dvd.mpr hdiv
      simpa [erdosQuartic, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, pow_two] using hd)

theorem wishpool_solution : wishpool_target_prop := by
  apply erdosQuarticFromDensity
  apply OAI.QuarticPowerFree.allDegrees erdosQuartic erdosQuarticIrreducible
  · rw [erdosQuarticDegree]
  · rw [erdosQuarticDegree]
    exact erdosQuarticLocal
