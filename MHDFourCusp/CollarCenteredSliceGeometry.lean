import FriedrichsNativeSlice
import FullCuspAtlas

set_option autoImplicit false
noncomputable section
namespace Cusp.LocalConstruction
open Set Filter Strip Cusp.Chain Cusp.Cartesian
open scoped ContDiff Topology
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def centerJoin (s c : ℝ) (x : Point 2) : Space 2 :=
  nativeJoin s x + c • e (some 0)

theorem centerJoin_deriv (s c : ℝ) (x : Point 2) :
    HasFDerivAt (centerJoin s c) (spatial 2) x := by
  have he : centerJoin s c = fun x => s • e none + spatial 2 x + c • e (some 0) :=
    funext fun x => congrArg (· + c • e (some 0)) (nativeJoin_spatial s x)
  rw [he]
  exact ((spatial 2).hasFDerivAt.const_add _).add_const _

theorem centerJoin_smooth (s c : ℝ) : ContDiff ℝ ∞ (centerJoin s c) := by
  have he : centerJoin s c = fun x => s • e none + spatial 2 x + c • e (some 0) :=
    funext fun x => congrArg (· + c • e (some 0)) (nativeJoin_spatial s x)
  rw [he]
  exact (contDiff_const.add (spatial 2).contDiff).add contDiff_const

theorem centerJoin_event (s c : ℝ) (x : Point 2) :
    centerJoin s c x = Cusp.FullAtlas.event s (c+x 0) (fun j => x j.succ) := by
  funext j
  cases j with
  | none => simp [centerJoin,nativeJoin_spatial,Cusp.FullAtlas.event,Cusp.FullAtlas.liftY,e,spatial]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [centerJoin,nativeJoin_spatial,Cusp.FullAtlas.event,Cusp.FullAtlas.liftY,e,spatial,add_comm]
    | succ j => simp [centerJoin,nativeJoin_spatial,Cusp.FullAtlas.event,Cusp.FullAtlas.liftY,e,spatial,Fin.succ_ne_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem centerJoin_mixed (s c : ℝ) (x : Point 2) (β : List (Fin 3))
    {g : Space 2 → E} (hg : ContDiffAt ℝ ∞ g (centerJoin s c x)) :
    mixed ax β (g ∘ centerJoin s c) x = mixed e (β.map some) g (centerJoin s c x) := by
  induction β generalizing g with
  | nil => rfl
  | cons j β ih =>
    rw [List.map_cons,mixed_cons,mixed_cons]
    have hh : directional ax j (g ∘ centerJoin s c) =ᶠ[𝓝 x]
        directional e (some j) g ∘ centerJoin s c := by
      filter_upwards [(centerJoin_smooth s c).continuous.continuousAt.tendsto.eventually
        (Cusp.Entry.diff_near hg)] with z hz
      unfold directional
      rw [(hz.hasFDerivAt.comp z (centerJoin_deriv s c z)).fderiv]
      simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,spatial_single]
    rw [(Cusp.Germ.mixed_eventuallyEq ax β hh).eq_of_nhds]
    exact ih (Cusp.Entry.dir_smooth e (some j) hg)

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.centerJoin_mixed
