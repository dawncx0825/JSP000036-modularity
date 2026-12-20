import Local
import LBridge

/-! The coefficient comparison is independent of modularity. -/
namespace JSP036

theorem LFunction_eq_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :
    E.LFunction n = coeff E n :=
  LFunction_eq_coeff_of_local E (local_eq E) n

theorem target_iff_ltarget : Target ↔ LTarget :=
  target_iff_ltarget_of_local (fun E _ => local_eq E)

theorem normalized (E : WeierstrassCurve ℚ) [E.IsElliptic] : E.LFunction 1 = 1 :=
  (LFunction_eq_coeff E 1).trans (coeff_one E)

#print axioms JSP036.LFunction_eq_coeff
#print axioms JSP036.target_iff_ltarget
#print axioms JSP036.normalized
end JSP036
