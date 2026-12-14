import SpectralBridge
import Hierarchy
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws

/-! A jointly convex spectral assignment over F₃ suffices. -/
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier Filter
namespace RectangleRigidity
noncomputable section

def ConvexPlane : Prop :=
  ∃ P : SpectralPlacementPrices (ZMod 3) Plane,
    ∀ {I : Type} [Fintype I] (T : Raw.{0} I (ZMod 3)), ConvexOn ℝ Set.univ (P.price T)

theorem rigidity_of_convex_plane (H : ConvexPlane) : IPRigidity := by
  obtain ⟨P,hP⟩ := H
  exact rigidity_of_fourier_plane (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)

theorem outside_of_rigidity (hr : IPRigidity) :
    ¬Formula.InPH (fun n => bitIP n (ZMod 3)) := by
  apply Formula.IP_not_in_PH
  filter_upwards [eventually_ge_atTop 100] with n hn
  exact hr hn

theorem outside_of_convex_plane (H : ConvexPlane) :
    ¬Formula.InPH (fun n => bitIP n (ZMod 3)) :=
  outside_of_rigidity (rigidity_of_convex_plane H)

theorem IP_not_in_PHcc_of_convex_plane (H : ConvexPlane) : ¬Formula.PHcc Formula.IP :=
  Formula.IP_of_not_InPH (outside_of_convex_plane H)

theorem walsh_of_convex_plane (H : ConvexPlane) : WalshRigidity := by
  obtain ⟨P,hP⟩ := H
  exact walsh_rigidity_of_fourier_plane (tangentPlane P) (tangentPlane_fourierPlaneLaws P hP)

#print axioms IP_not_in_PHcc_of_convex_plane
end
end RectangleRigidity
