import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.BigOperators.Finprod

/-! Formal Dirichlet series over the rational primes. -/

namespace JSP036
open ArithmeticFunction IsDedekindDomain NumberField Filter
open Rat.HeightOneSpectrum (primesEquiv)
noncomputable section

private theorem mul_eq_right_of_one_on_divisors {f : ArithmeticFunction ℤ}
    (g : ArithmeticFunction ℤ) {n : ℕ}
    (hf : ∀ d, d ∣ n → f d = (1 : ArithmeticFunction ℤ) d) :
    (f * g) n = g n := by
  conv_rhs => rw [← one_mul g]
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hf x.1 (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx))]

section
variable {ι : Type*} (e : ι ≃ Nat.Primes) (F : ι → PowerSeries ℤ)
    (hF : ∀ i, (F i).constantCoeff = 1)
include hF

private theorem other_factor (i j : ι) (h : i ≠ j) (k : ℕ) :
    ofPowerSeries (e i).val (F i) ((e j).val ^ k) =
      (1 : ArithmeticFunction ℤ) ((e j).val ^ k) := by
  by_cases hk : k = 0
  · simp [hk, hF]
  rw [one_apply_ne (by simp [(e j).property.ne_one, hk]),
      ofPowerSeries_apply (e i).property.one_lt, Function.extend_apply', Pi.zero_apply]
  rintro ⟨m, hm⟩
  change (e i).val ^ m = (e j).val ^ k at hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (show (e j).val ^ k ≠ 1 by simp [(e j).property.ne_one, hk])
      (hm.symm.trans (pow_zero _))
  have hd : (e i).val ∣ (e j).val ^ k := hm ▸ dvd_pow_self _ hm0
  exact h (e.injective (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (e i).property
    (e j).property).mp ((e i).property.dvd_of_dvd_pow hd))))

private theorem other_factors (j : ι) (s : Finset ι) (h : j ∉ s) (k : ℕ) :
    (∏ i ∈ s, ofPowerSeries (e i).val (F i)) ((e j).val ^ k) =
      (1 : ArithmeticFunction ℤ) ((e j).val ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_eq_right_of_one_on_divisors, ih]
    · exact fun hj => h (Finset.mem_insert_of_mem hj)
    · intro d hd
      obtain ⟨l, _, rfl⟩ := (Nat.dvd_prime_pow (e j).property).mp hd
      exact other_factor e F hF i j (by rintro rfl; exact h (Finset.mem_insert_self _ _)) l

theorem eulerProduct_prime_power (j : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (e i).val (F i)) ((e j).val ^ k) =
      (F j).coeff k := by
  classical
  let : Northcott (fun i => (e i).val) := by
    constructor
    intro b
    exact (Set.finite_Iic b).preimage (f := fun i => (e i).val)
      (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨s, hs, hj⟩ := ((tendsTo_eulerProduct_ofPowerSeries (fun i => (e i).val)
    F hF ((e j).val ^ k)).and (eventually_ge_atTop ({j} : Finset ι))).exists
  rw [← hs, ← Finset.prod_erase_mul s _ (show j ∈ s from hj (Finset.mem_singleton_self _)),
    mul_eq_right_of_one_on_divisors, ofPowerSeries_apply_pow (e j).property.one_lt]
  intro d hd
  obtain ⟨l, _, rfl⟩ := (Nat.dvd_prime_pow (e j).property).mp hd
  exact other_factors e F hF j _ (Finset.notMem_erase _ _) l

/-- Every nontrivial factor of the finprod comes from a prime divisor of n. -/
theorem eulerProduct_coeff (n : ℕ) :
    eulerProduct (fun i => ofPowerSeries (e i).val (F i)) n =
      if n = 0 then 0 else ∏ᶠ p : Nat.Primes, (F (e.symm p)).coeff (n.factorization p.val) := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  have hm := isMultiplicative_eulerProduct (fun i => ofPowerSeries (e i).val (F i))
    (fun i => isMultiplicative_ofPowerSeries_of_isPrimePow (e i).val
      (e i).property.isPrimePow (F i) (hF i))
  let emb : {p // p ∈ n.primeFactors} ↪ Nat.Primes :=
    ⟨fun p => ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)⟩
  rw [hm.multiplicative_factorization _ hn, ite_eq_right hn,
    finprod_eq_prod_of_mulSupport_subset _ (s := n.primeFactors.attach.map emb)]
  · rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_attach, Finset.prod_map]
    refine Finset.prod_congr rfl fun p _ => ?_
    have h := eulerProduct_prime_power e F hF (e.symm (emb p)) (n.factorization p.val)
    rw [e.apply_symm_apply] at h
    exact h
  · intro p hp
    have hd : p.val ∣ n := by
      by_contra h
      apply hp
      simp [Nat.factorization_eq_zero_of_not_dvd h, hF]
    exact Finset.mem_map.mpr ⟨⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property, hd, hn⟩⟩,
      Finset.mem_attach _ _, rfl⟩
end

theorem card_res (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v).val := by
  let : Fact (Nat.Prime (primesEquiv v).val) := ⟨(primesEquiv v).property⟩
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv e).trans
    PadicInt.residueField).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem LFunction_eq_finprod (E : WeierstrassCurve ℚ) (n : ℕ) :
    E.LFunction n = if n = 0 then 0 else ∏ᶠ p : Nat.Primes,
      let v := (primesEquiv (R := 𝓞 ℚ)).symm p
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)).coeff (n.factorization p.val) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp_rw [card_res]
  exact eulerProduct_coeff (primesEquiv (R := 𝓞 ℚ))
    (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    (by intro v; simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]) n

#print axioms JSP036.eulerProduct_coeff
#print axioms JSP036.card_res
#print axioms JSP036.LFunction_eq_finprod
end
end JSP036
