import Bridge
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Prime Hecke operators for weight two and trivial character.
This proof uses only Mathlib. In particular the Fourier calculation
does not require a newform, conductor or multiplicity-one assumption.
-/
namespace JSP036
open UpperHalfPlane Function.Periodic CongruenceSubgroup

noncomputable section

def shift (p : Nat.Primes) (b : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + b) / p.val, by
    rw [← Complex.ofReal_natCast p.val, Complex.div_ofReal_im,
      Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos z.im_pos (Nat.cast_pos.mpr p.2.pos)⟩

def dilate (p : Nat.Primes) (z : ℍ) : ℍ :=
  ⟨(p.val : ℂ) * z, by
    rw [Complex.mul_im, Complex.natCast_im, zero_mul, add_zero, Complex.natCast_re]
    exact mul_pos (Nat.cast_pos.mpr p.2.pos) z.im_pos⟩

/-- The standard weight-two prime operator on Γ₀(N).
When p divides N only the U_p term survives. -/
def primeOperator (N : ℕ) (p : Nat.Primes) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (∑ b ∈ Finset.range p.val, f (shift p b z)) / (p.val : ℂ) +
  if p.val ∣ N then 0 else (p.val : ℂ) * f (dilate p z)

private theorem shift_pow (p : Nat.Primes) (z : ℍ) (b n : ℕ) :
    qParam 1 (shift p b z) ^ n =
      qParam 1 (shift p 0 z) ^ n *
      (Complex.exp (2 * Real.pi * Complex.I / (p.val : ℂ)) ^ n) ^ b := by
  have hx : qParam 1 (shift p b z) =
      qParam 1 (shift p 0 z) * Complex.exp (2 * Real.pi * Complex.I / (p.val : ℂ)) ^ b := by
    simp only [shift, qParam, Complex.ofReal_one, div_one, Nat.cast_zero, add_zero]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [hx, mul_pow, pow_right_comm]

private theorem shift_cancel (p : Nat.Primes) (z : ℍ) (n : ℕ) :
    qParam 1 (shift p 0 z) ^ (p.val * n) = qParam 1 z ^ n := by
  rw [pow_mul]
  congr 1
  simp only [shift, qParam, Complex.ofReal_one, div_one, Nat.cast_zero, add_zero]
  rw [← Complex.exp_nat_mul, ← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.2.ne_zero)]

private theorem shift_filter (p : Nat.Primes) (z : ℍ) (n : ℕ) :
    (∑ b ∈ Finset.range p.val, qParam 1 (shift p b z) ^ n) =
      if p.val ∣ n then (p.val : ℂ) * qParam 1 z ^ (n / p.val) else 0 := by
  rw [Finset.sum_congr (rfl : Finset.range p.val = _) (fun b _ => shift_pow p z b n)]
  rw [← Finset.mul_sum]
  have h := Complex.isPrimitiveRoot_exp p.val p.2.ne_zero
  by_cases hd : p.val ∣ n
  · rw [ite_eq_left hd, (h.pow_eq_one_iff_dvd n).mpr hd]
    obtain ⟨m, rfl⟩ := hd
    rw [shift_cancel, Nat.mul_div_cancel_left _ p.2.pos]
    simp [mul_comm]
  · rw [ite_eq_right hd, geom_sum_eq (mt (h.pow_eq_one_iff_dvd n).mp hd),
        pow_right_comm, h.pow_eq_one, one_pow, sub_self, zero_div, mul_zero]

private theorem average_series (p : Nat.Primes) (f : ℍ → ℂ) (a : ℕ → ℂ)
    (hf : ∀ w : ℍ, HasSum (fun n : ℕ => a n * qParam 1 w ^ n) (f w)) (z : ℍ) :
    HasSum (fun n => a (p.val * n) * qParam 1 z ^ n)
      ((∑ b ∈ Finset.range p.val, f (shift p b z)) / (p.val : ℂ)) := by
  have hs := (hasSum_sum (s := Finset.range p.val)
    (f := fun b n => a n * qParam 1 (shift p b z) ^ n)
    (a := fun b => f (shift p b z)) (fun b _ => hf (shift p b z))).div_const (p.val : ℂ)
  simp_rw [← Finset.mul_sum, shift_filter] at hs
  have hi : Function.Injective (fun n => p.val * n) :=
    fun _ _ h => Nat.mul_left_cancel p.2.pos h
  have ht := (hi.hasSum_iff (f := fun n => a n * (if p.val ∣ n then
      (p.val : ℂ) * qParam 1 z ^ (n / p.val) else 0) / (p.val : ℂ)) (by
        intro n hn
        have hd : ¬p.val ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
        simp [hd])).mpr hs
  refine ht.congr_fun fun n => ?_
  simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ p.2.pos]
  have hn : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  field_simp

private theorem dilation_series (N : ℕ) (p : Nat.Primes) (f : ℍ → ℂ) (a : ℕ → ℂ)
    (hf : ∀ w : ℍ, HasSum (fun n : ℕ => a n * qParam 1 w ^ n) (f w)) (z : ℍ) :
    HasSum (fun n => (if p.val ∣ n ∧ ¬p.val ∣ N then (p.val : ℂ) * a (n/p.val)
      else 0) * qParam 1 z ^ n)
      (if p.val ∣ N then 0 else (p.val : ℂ) * f (dilate p z)) := by
  by_cases hd : p.val ∣ N
  · simp [hd]
  simp only [hd, not_false_eq_true, and_true, ↓reduceIte]
  have hi : Function.Injective (fun n => p.val * n) :=
    fun _ _ h => Nat.mul_left_cancel p.2.pos h
  refine (hi.hasSum_iff ?_).mp ?_
  · intro n hn
    have hd' : ¬p.val ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [hd']
  · refine ((hf (dilate p z)).mul_left (p.val : ℂ)).congr_fun fun n => ?_
    have hq : qParam 1 (dilate p z) = qParam 1 z ^ p.val := by
      simp only [dilate, qParam, Complex.ofReal_one, div_one]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ p.2.pos,
      hq, pow_mul, mul_assoc]

/-- A coefficient identity at one prime gives the analytic eigenvalue equation
on the entire upper half-plane. -/
theorem primeOperator_eigen {N : ℕ} [NeZero N] (p : Nat.Primes)
    (f : CuspForm (Gamma0 N) 2) (eigenvalue : ℂ)
    (h : ∀ n : ℕ, (qExpansion 1 f).coeff (p.val * n) +
      (if p.val ∣ n ∧ ¬p.val ∣ N then (p.val : ℂ) * (qExpansion 1 f).coeff (n/p.val)
      else 0) = eigenvalue * (qExpansion 1 f).coeff n) :
    primeOperator N p f = eigenvalue • (f : ℍ → ℂ) := by
  let a := fun n => (qExpansion 1 f).coeff n
  have hf : ∀ w : ℍ, HasSum (fun n : ℕ => a n * qParam 1 w ^ n) (f w) :=
    ModularForm.hasSum_qExpansion f one_pos (by simp)
  funext z
  have hs := (average_series p f a hf z).add (dilation_series N p f a hf z)
  refine hs.unique (((hf z).mul_left eigenvalue).congr_fun fun n => ?_)
  exact (add_mul _ _ _).symm.trans (by rw [show a (p.val * n) + _ = eigenvalue * a n from h n, mul_assoc])

#print axioms JSP036.primeOperator_eigen
end
end JSP036
