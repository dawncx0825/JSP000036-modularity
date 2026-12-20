import Bridge
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
The local polynomial at a finite place of ℚ.

We compare *independently chosen* minimal models. Minimality in each direction
forces the inverse scale factor of the corresponding change of variables to be
integral, so the change descends to a change of integral models by a unit.
Over the residue field we compare point counts by an explicit affine bijection,
and compare the tangent polynomials by an affine substitution and a nonzero
scalar. This works also in residue characteristics two and three.

Related methods for a single local field appear in OpenAI's RankCircuits
(Analytic/HW/Variable, Analytic/HW/Reduction and XL/Reef/Pier). The proofs
below use only Mathlib.
-/
namespace JSP036
open WeierstrassCurve Polynomial
noncomputable section

section
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- Minimality bounds the inverse scale of any change to an integral equation. -/
private theorem minimal_inv_integral (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R]
    (c : VariableChange K) (h : WeierstrassCurve.IsIntegral R (c • W)) :
    ∃ r : R, algebraMap R K r = ↑c.u⁻¹ := by
  have hh : (valuation_Δ_aux R (c • W)).val ≤
      (valuation_Δ_aux R ((1 : VariableChange K) • W)).val :=
    (IsMinimal.val_Δ_maximal (W := W)).le h
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow] at hh
  apply mem_integers_of_valuation_le_one K
  intro v
  have hv : v = maximalIdeal R := by
    ext1
    exact IsLocalRing.eq_maximalIdeal v.isMaximal
  rw [hv]
  by_contra! hn
  have hΔ : 0 < valuation K (maximalIdeal R) W.Δ :=
    pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr W.isUnit_Δ.ne_zero)
  exact (lt_mul_of_one_lt_left hΔ (one_lt_pow₀ hn (by decide : 12 ≠ 0))).not_ge hh

omit [IsDomain R] [IsDomain S] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [IsFractionRing R K] [IsFractionRing S L] in
private theorem transport_integral
    (i : R ≃+* S) (j : K ≃+* L)
    (hc : ∀ r : R, j (algebraMap R K r) = algebraMap S L (i r))
    (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W] :
    ((W.integralModel R).map i.toRingHom).map (algebraMap S L) = W.map j.toRingHom := by
  have e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K) :=
    DFunLike.ext _ _ (fun r => (hc r).symm)
  rw [WeierstrassCurve.map_map, e, ← WeierstrassCurve.map_map]
  exact congrArg (fun A => A.map j.toRingHom) (W.baseChange_integralModel_eq R)

/-- Comparing both directions gives a unit scale and hence an integral change. -/
private theorem integral_change
    (i : R ≃+* S) (j : K ≃+* L)
    (hc : ∀ r : R, j (algebraMap R K r) = algebraMap S L (i r))
    (W : WeierstrassCurve K) (V : WeierstrassCurve L)
    [W.IsMinimal R] [V.IsMinimal S] [W.IsElliptic] [V.IsElliptic]
    (c : VariableChange L) (he : c • W.map j.toRingHom = V) :
    ∃ d : VariableChange S, d • (W.integralModel R).map i.toRingHom = V.integralModel S := by
  have hW := transport_integral i j hc W
  have : WeierstrassCurve.IsIntegral S (W.map j.toRingHom) := ⟨_, hW.symm⟩
  have hcinv (s : S) : j.symm (algebraMap S L s) = algebraMap R K (i.symm s) := by
    apply j.injective
    rw [RingEquiv.apply_symm_apply, hc, RingEquiv.apply_symm_apply]
  have hV := transport_integral i.symm j.symm hcinv V
  have hj : (W.map j.toRingHom).map j.symm.toRingHom = W := by
    rw [WeierstrassCurve.map_map, show j.symm.toRingHom.comp j.toRingHom = RingHom.id K
      from DFunLike.ext _ _ j.symm_apply_apply, WeierstrassCurve.map_id]
  have ht : c.map j.symm.toRingHom • W = V.map j.symm.toRingHom := by
    rw [← he, ← map_variableChange, hj]
  obtain ⟨r, hr⟩ := minimal_inv_integral R W (c.map j.symm.toRingHom)
    (by rw [ht]; exact ⟨_, hV.symm⟩)
  obtain ⟨s, hs⟩ := minimal_inv_integral S V c⁻¹ (by rw [← he, inv_smul_smul]; infer_instance)
  change algebraMap S L s = ↑(c.u⁻¹)⁻¹ at hs
  rw [inv_inv] at hs
  have hr' : algebraMap S L (i r) = ↑c.u⁻¹ := by
    rw [← hc, hr, VariableChange.map_u, ← map_inv]
    exact j.apply_symm_apply _
  have hu : s * i r = 1 := by
    apply IsFractionRing.injective S L
    rw [map_mul, hs, hr', Units.mul_inv, map_one]
  let u : Sˣ := ⟨s, i r, hu, (mul_comm ..).trans hu⟩
  obtain ⟨d, hd⟩ := variableChange_integral_of_u_integral he (u := u) hs
  refine ⟨d, WeierstrassCurve.map_injective (IsFractionRing.injective S L) ?_⟩
  change (d • (W.integralModel R).map i.toRingHom).map (algebraMap S L) = _
  rw [← map_variableChange, hW, show d.map (algebraMap S L) = c from hd, he]
  exact (V.baseChange_integralModel_eq S).symm

end

section
private def tangent {F : Type*} [CommRing F] (W : WeierstrassCurve F) : F[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private theorem map_tangent {F G : Type*} [CommRing F] [CommRing G]
    (W : WeierstrassCurve F) (i : F →+* G) :
    (tangent W).map i = tangent (W.map i) := by
  simp [tangent, map_ofNat]

variable {F G : Type*} [Field F] [Field G] (W : WeierstrassCurve F)

set_option maxHeartbeats 800000 in
private theorem tangent_substitution (c : VariableChange F) :
    (tangent (c • W)).comp (C (↑c.u⁻¹ : F) * (X - C c.s)) =
      C ((↑c.u⁻¹ : F)^6) * tangent W := by
  simp only [tangent, add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [variableChange_b₂, variableChange_b₄, variableChange_b₆,
    variableChange_a₁, variableChange_a₂, c₄,
    _root_.map_mul, _root_.map_sub, _root_.map_add, _root_.map_pow, map_ofNat]
  ring

private theorem tangent_change (c : VariableChange F) (h : (tangent W).Splits) :
    (tangent (c • W)).Splits := by
  have hn : (C (↑c.u⁻¹ : F) * (X - C c.s)).natDegree = 1 := by
    rw [natDegree_C_mul (Units.ne_zero _), natDegree_X_sub_C]
  rw [splits_iff_comp_splits_of_natDegree_eq_one hn, tangent_substitution]
  exact (Splits.C _).mul h

private theorem tangent_iff (i : F ≃+* G) (d : VariableChange G) :
    (tangent W).Splits ↔ (tangent (d • W.map i.toRingHom)).Splits := by
  rw [show (tangent (d • W.map i.toRingHom)).Splits ↔
      (tangent (W.map i.toRingHom)).Splits from
      ⟨fun h => by simpa using tangent_change _ d⁻¹ h, tangent_change _ d⟩, ← map_tangent]
  constructor
  · exact fun h => h.map _
  · intro h
    have h' := h.map i.symm.toRingHom
    rwa [Polynomial.map_map, show i.symm.toRingHom.comp i.toRingHom = RingHom.id F
      from DFunLike.ext _ _ i.symm_apply_apply, Polynomial.map_id] at h'
end

section
variable {F G : Type*} [Field F] [Field G] (W : WeierstrassCurve F) [W.IsElliptic]
private theorem point_map_card (i : F ≃+* G) :
    Nat.card W.toAffine.Point = Nat.card (W.map i.toRingHom).toAffine.Point := by
  apply Nat.card_congr
  refine W.toAffine.pointEquiv.trans (Equiv.trans ?_ (W.map i.toRingHom).toAffine.pointEquiv.symm)
  refine Equiv.optionCongr (Equiv.subtypeEquiv (Equiv.prodCongr i.toEquiv i.toEquiv) ?_)
  intro p
  exact (W.toAffine.map_equation (f := i.toRingHom) i.injective p.1 p.2).symm

set_option maxHeartbeats 600000 in
private theorem point_change_card (d : VariableChange F) :
    Nat.card W.toAffine.Point = Nat.card (d • W).toAffine.Point := by
  symm
  apply Nat.card_congr
  refine (d • W).toAffine.pointEquiv.trans (Equiv.trans ?_ W.toAffine.pointEquiv.symm)
  let e : F × F ≃ F × F :=
    { toFun := fun p => (d.u^2 * p.1 + d.r, d.u^3 * p.2 + d.s*d.u^2*p.1 + d.t)
      invFun := fun p => ((p.1-d.r)/d.u^2, (p.2-d.s*(p.1-d.r)-d.t)/d.u^3)
      left_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring }
  refine Equiv.optionCongr (Equiv.subtypeEquiv e ?_)
  rintro ⟨x,y⟩
  symm
  rw [Affine.equation_iff', Affine.equation_iff']
  refine Iff.trans ?_ (mul_eq_zero_iff_left (pow_ne_zero 6 d.u.ne_zero))
  apply iff_of_eq
  congr 1
  simp only [e, Equiv.coe_fn_mk, toAffine, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring
end

open Classical in
private def atResidue {F : Type*} [Field F] (W : WeierstrassCurve F) : ℤ[X] :=
  let q : ℤ := Nat.card F
  let a : ℤ := q + 1 - Nat.card W.toAffine.Point
  if W.IsElliptic then 1 - C a * X + C q * X ^ 2
  else if W.c₄ ≠ 0 then (if (tangent W).Splits then 1 - X else 1 + X)
  else 1

private theorem atResidue_eq {F G : Type*} [Field F] [Field G]
    (i : F ≃+* G) (W : WeierstrassCurve F) (d : VariableChange G) :
    atResidue W = atResidue (d • W.map i.toRingHom) := by
  have hg : W.IsElliptic ↔ (d • W.map i.toRingHom).IsElliptic := by
    rw [isElliptic_iff, isElliptic_iff, variableChange_Δ, map_Δ]
    simp [isUnit_iff_ne_zero]
  have hm : W.c₄ ≠ 0 ↔ (d • W.map i.toRingHom).c₄ ≠ 0 := by
    rw [variableChange_c₄, map_c₄]
    simp
  unfold atResidue
  dsimp only
  by_cases h : W.IsElliptic
  · rw [ite_eq_left h, ite_eq_left (hg.mp h), Nat.card_congr i.toEquiv, point_map_card W i,
      point_change_card (W.map i.toRingHom) d]
  · rw [ite_eq_right h, ite_eq_right (hg.not.mp h)]
    classical
    exact if_congr hm (if_congr (tangent_iff W i d) rfl rfl) rfl

section
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

private theorem local_eq_atResidue (W : WeierstrassCurve K) :
    W.localPolynomial R = atResidue ((W.minimal R).reduction R) := by
  let D := W.minimal R
  let U := D.reduction R
  have hg : D.HasGoodReduction R ↔ U.IsElliptic :=
    hasGoodReduction_iff_isElliptic_reduction R
  unfold localPolynomial atResidue
  dsimp only
  by_cases h : D.HasGoodReduction R
  · rw [ite_eq_left h, ite_eq_left (hg.mp h)]
  rw [ite_eq_right h, ite_eq_right (hg.not.mp h)]
  have hm : D.HasMultiplicativeReduction R ↔ U.c₄ ≠ 0 := by
    have hc : valuation K (maximalIdeal R) D.c₄ = 1 ↔ U.c₄ ≠ 0 := by
      rw [← integralModel_c₄_eq R D, valuation_eq_one_iff_notMem]
      unfold U reduction
      rw [map_c₄, Ne, IsLocalRing.residue_eq_zero_iff]
      rfl
    rw [← hc]
    rcases D.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R with
      a | b | c
    · contradiction
    · exact iff_of_true b b.multiplicativeReduction
    · exact iff_of_false c.not_hasMultiplicativeReduction c.additiveReduction.ne
  by_cases m : D.HasMultiplicativeReduction R
  · have hs : D.HasSplitMultiplicativeReduction R ↔ (tangent U).Splits := by
      unfold U reduction
      rw [← map_tangent]
      exact ⟨fun s => s.splitMultiplicativeReduction, fun s => ⟨s⟩⟩
    rw [ite_eq_left m, ite_eq_left (hm.mp m)]
    by_cases s : D.HasSplitMultiplicativeReduction R
    · rw [ite_eq_left s, ite_eq_left (hs.mp s)]
    · rw [ite_eq_right s, ite_eq_right (hs.not.mp s)]
  · have s : ¬ D.HasSplitMultiplicativeReduction R := fun a => m a.toHasMultiplicativeReduction
    rw [ite_eq_right s, ite_eq_right m, ite_eq_right (hm.not.mp m)]

/-- Local Euler polynomials are invariant under compatible isomorphisms of
discrete valuation rings and their fraction fields. This includes primes 2 and 3. -/
theorem localPolynomial_congr
    (i : R ≃+* S) (j : K ≃+* L)
    (hc : ∀ r : R, j (algebraMap R K r) = algebraMap S L (i r))
    (W : WeierstrassCurve K) (V : WeierstrassCurve L)
    [W.IsElliptic] [V.IsElliptic] (h : W.map j.toRingHom = V) :
    W.localPolynomial R = V.localPolynomial S := by
  let a := (W.exists_isMinimal R).choose
  let b := (V.exists_isMinimal S).choose
  let c := b * (a.map j.toRingHom)⁻¹
  have he : c • (W.minimal R).map j.toRingHom = V.minimal S := by
    change (b * (a.map j.toRingHom)⁻¹) • (a • W).map j.toRingHom = b • V
    rw [mul_smul, ← map_variableChange, inv_smul_smul, h]
  have hw : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  have hv : (V.minimal S).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨d, hd⟩ := integral_change i j hc (W.minimal R) (V.minimal S) c he
  let e := IsLocalRing.ResidueField.mapEquiv i
  have comm : e.toRingHom.comp (IsLocalRing.residue R) =
      (IsLocalRing.residue S).comp i.toRingHom :=
    rfl
  rw [local_eq_atResidue, local_eq_atResidue,
    atResidue_eq e _ (d.map (IsLocalRing.residue S)), reduction, reduction,
    WeierstrassCurve.map_map, comm, ← WeierstrassCurve.map_map, map_variableChange, hd]
end

open NumberField IsDedekindDomain Rat.HeightOneSpectrum

/-- Mathlib's number-field factor agrees with the usual p-adic factor
at every finite place of the rational field. -/
theorem local_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : HeightOneSpectrum (𝓞 ℚ)) :
    (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      localPoly E (primesEquiv v) := by
  let : Fact (Nat.Prime (primesEquiv v).val) := ⟨(primesEquiv v).property⟩
  let i := (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  let j := (adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  refine localPolynomial_congr i j (fun _ => rfl) (E.map (algebraMap ℚ (v.adicCompletion ℚ)))
    (E.map (algebraMap ℚ (Padic (primesEquiv v).val))) ?_
  rw [WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

#print axioms JSP036.localPolynomial_congr
#print axioms JSP036.local_eq
end
end JSP036
