import FriedrichsActualFinitePatch
import FriedrichsRepoCell
import SobolevSum

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain Cusp.Cartesian
open scoped ContDiff
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

omit [Fact (0 < p)] [Fact (0 < q)] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cover_eq_of_two_periods (u : Point 2 → E)
    (hp : Function.Periodic u (p • ax 1)) (hq : Function.Periodic u (q • ax 2))
    {x y : Point 2} (h : cover3 (p := p) (q := q) x = cover3 y) :
    u x = u y := by
  have hz : cover3 (p := p) (q := q) (x-y) = 0 := by rw [cover3_sub,h,sub_self]
  have h0 : (x-y) 0 = 0 := congrArg Prod.fst hz
  have h1 : (((x-y) 1 : ℝ) : AddCircle p) = 0 := congrArg (fun x : Cylinder3 p q => x.2.1) hz
  have h2 : (((x-y) 2 : ℝ) : AddCircle q) = 0 := congrArg (fun x : Cylinder3 p q => x.2.2) hz
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff p).mp h1
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff q).mp h2
  have hd : x-y = m • (p • ax 1) + n • (q • ax 2) := by
    funext j
    fin_cases j
    · simpa [Pi.single_apply] using h0
    · simpa [Pi.single_apply,mul_comm] using hm.symm
    · simpa [Pi.single_apply,mul_comm] using hn.symm
  have hx : x = (y + m • (p • ax 1)) + n • (q • ax 2) := by
    rw [add_assoc,← hd]; abel
  exact (congrArg u hx).trans (((hq.zsmul n) _).trans ((hp.zsmul m) _))

def descendSlice (u : Point 2 → E) : Cylinder3 p q → E := u ∘ cylinderSection

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem descendSlice_cover (u : Point 2 → E)
    (hp : Function.Periodic u (p • ax 1)) (hq : Function.Periodic u (q • ax 2)) :
    descendSlice u ∘ (cover3 (p := p) (q := q)) = u := by
  funext x
  exact cover_eq_of_two_periods u hp hq (cover3_cylinderSection (cover3 x))

theorem nativeJoin_spatial (t : ℝ) (x : Point 2) :
    nativeJoin t x = t • e (none : Index 2) + spatial 2 x := by
  funext j
  cases j <;> simp [nativeJoin,e]

theorem nativeJoin_shift (t : ℝ) (x : Point 2) (r : ℝ) (j : Fin 3) :
    nativeJoin t (x + r • ax j) = nativeJoin t x + r • e (some j) := by
  simp only [nativeJoin_spatial,map_add,map_smul,spatial_single,add_assoc]

theorem native_slice_smooth (g : Space 2 → E) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => g (nativeJoin t x)) := by
  have he : (fun x => nativeJoin t x) = fun x => t • e (none : Index 2) + spatial 2 x :=
    funext (nativeJoin_spatial t)
  apply hg.comp
  change ContDiff ℝ ∞ (fun x => nativeJoin t x)
  rw [he]
  exact contDiff_const.add (spatial 2).contDiff

theorem native_slice_mixed (g : Space 2 → E) (hg : ContDiff ℝ ∞ g) (t : ℝ) (β : List (Fin 3)) :
    mixed ax β (fun x => g (nativeJoin t x)) =
      fun x => mixed e (β.map some) g (nativeJoin t x) := by
  induction β generalizing g with
  | nil => rfl
  | cons j β ih =>
    rw [List.map_cons,mixed_cons,mixed_cons]
    have hh : directional ax j (fun x => g (nativeJoin t x)) =
        fun x => directional e (some j) g (nativeJoin t x) := by
      funext x
      have hJoin : HasFDerivAt (nativeJoin t) (spatial 2) x := by
        have he : nativeJoin t = fun x => t • e (none : Index 2) + spatial 2 x :=
          funext (nativeJoin_spatial t)
        rw [he]
        exact (spatial 2).hasFDerivAt.const_add _
      change fderiv ℝ (g ∘ nativeJoin t) x (ax j) = _
      rw [((hg.differentiable (by simp) _).hasFDerivAt.comp x hJoin).fderiv]
      simp only [ContinuousLinearMap.comp_apply,spatial_single,directional]
    rw [hh]
    exact ih _ (Cusp.Embedding.mixed_smooth e [some j] hg)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.native_slice_mixed
#print axioms Cusp.LocalConstruction.descendSlice_cover
