import Statement
import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
import OAI.NumberTheory.RankCircuits.XL.Classic.Song

namespace JSP036
open OAI.NumberTheory.RankCircuits.XL

/-- The two coefficients of each local polynomial fix the entire prime-power sequence. -/
theorem match_pp (E : WeierstrassCurve ℚ) (A : Classic.Atlas)
    (q : Nat.Primes) (hp : localPoly E q = A.poly q) (k : ℕ) :
    pp (-(localPoly E q).coeff 1) ((localPoly E q).coeff 2) k = A.pp q k := by
  rw [hp]
  have h : -(A.poly q).coeff 1 = A.trace q ∧ (A.poly q).coeff 2 = A.det q :=
    recover _ _
  rw [h.1, h.2]
  induction k using Nat.twoStepInduction with
  | zero => rw [pp, Classic.Atlas.pp]
  | one => rw [pp, Classic.Atlas.pp]
  | more k h₀ h₁ => rw [pp, Classic.Atlas.pp, h₀, h₁]

theorem match_all (E : WeierstrassCurve ℚ) (A : Classic.Atlas)
    (hpoly : ∀ q, localPoly E q = A.poly q) : coeff E = A.coeff := by
  funext n
  unfold coeff Classic.Atlas.coeff
  split
  · rfl
  exact finprod_congr fun q => match_pp E A q (hpoly q) _

theorem transfer (h : Modularity) : Target := by
  apply of_series
  intro E hE
  obtain ⟨A, ⟨N, hA⟩, hpoly⟩ := h E hE
  obtain ⟨f, hs, _⟩ := hA.cusp
  refine ⟨N, hA.pos, f, ?_⟩
  rw [match_all E A hpoly]
  exact hs

#print axioms JSP036.match_pp
#print axioms JSP036.transfer
end JSP036

namespace JSP036
open OAI.NumberTheory.RankCircuits.XL
open CongruenceSubgroup UpperHalfPlane
theorem transfer_hecke (h : Modularity) : HeckeTarget := by
  intro E hE
  obtain ⟨A, ⟨N, hA⟩, hpoly⟩ := h E hE
  obtain ⟨f, hs, _⟩ := hA.cusp
  let : NeZero N := ⟨hA.pos.ne'⟩
  have hcoef (n : ℕ) : (qExpansion 1 f).coeff n = (A.coeff n : ℂ) :=
    (ModularFormClass.qExpansion_coeff_unique (f := f)
      (c := fun i => (A.coeff i : ℂ)) one_pos (by simp) hs n).symm
  refine ⟨N, hA.pos, f, ?_⟩
  dsimp only
  refine ⟨?_, by rw [hcoef, A.coeff_one, Int.cast_one], ?_⟩
  · intro n
    rw [hcoef, match_all E A hpoly]
  intro q
  have hg : A.good q ↔ ¬q.val ∣ N := by
    rw [hA.good]
    exact ⟨fun he hd => (q.2.factorization_pos_of_dvd hA.pos.ne' hd).ne' he,
      Nat.factorization_eq_zero_of_not_dvd⟩
  have hd : A.det q = (if q.val ∣ N then 0 else (q.val : ℤ)) := by
    by_cases hq : q.val ∣ N
    · rw [Classic.Atlas.det, ite_eq_right (mt hg.mp (not_not.mpr hq)), ite_eq_left hq]
    · rw [Classic.Atlas.det, ite_eq_left (hg.mpr hq), ite_eq_right hq]
  have hp : -(localPoly E q).coeff 1 = A.trace q ∧
      (localPoly E q).coeff 2 = A.det q := by
    have hpoly_q := hpoly q
    change localPoly E q = A.poly q at hpoly_q
    rw [hpoly_q]
    exact recover _ _
  rw [hcoef q.val, A.coeff_prime, hp.1, hp.2]
  refine ⟨rfl, hd, ?_, ?_⟩
  · intro hq
    simpa only [Ne, Int.cast_eq_zero] using
      hA.bad q (mt hg.mp (not_not.mpr hq))
  · intro n
    rw [hcoef, hcoef, hcoef, A.coeff_rec, hd]
    by_cases hq : q.val ∣ N <;> by_cases hn : q.val ∣ n <;> simp [hq, hn]

#print axioms JSP036.transfer_hecke
end JSP036

namespace JSP036
open OAI.NumberTheory.RankCircuits.XL

/-- Absolute convergence follows from the Atlas coefficient bound. -/
theorem summable_of_modularity (h : Modularity)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) s := by
  obtain ⟨A, _, hpoly⟩ := h E inferInstance
  have he : (fun n => (E.LFunction n : ℂ)) = A.tune := by
    funext n
    rw [LFunction_eq_coeff, match_all E A hpoly, Classic.Atlas.tune]
  rw [he]
  exact A.tune_summable hs

#print axioms JSP036.summable_of_modularity
end JSP036
