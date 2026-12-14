import ConvexPlane
import OAI.LinearAlgebra.SpectralBooks.FinitePlaneCriterion

/-! A single finite tensor spectrum witness over F₃ is sufficient. -/
open OAI.LinearAlgebra.SpectralBooks
namespace RectangleRigidity

theorem rigidity_of_witness (hw : HasNonTreeWireMetric (ZMod 3)) : IPRigidity :=
  rigidity_of_convex_plane (exists_jointly_convex_spectral_plane hw)

theorem outside_of_witness (hw : HasNonTreeWireMetric (ZMod 3)) :
    ¬Formula.InPH (fun n => bitIP n (ZMod 3)) :=
  outside_of_rigidity (rigidity_of_witness hw)

theorem IP_not_in_PHcc_of_witness (hw : HasNonTreeWireMetric (ZMod 3)) :
    ¬Formula.PHcc Formula.IP :=
  Formula.IP_of_not_InPH (outside_of_witness hw)

theorem walsh_of_witness (hw : HasNonTreeWireMetric (ZMod 3)) : WalshRigidity :=
  walsh_of_convex_plane (exists_jointly_convex_spectral_plane hw)

#print axioms walsh_of_witness
#print axioms IP_not_in_PHcc_of_witness
#print axioms rigidity_of_witness
#print axioms outside_of_witness
end RectangleRigidity
