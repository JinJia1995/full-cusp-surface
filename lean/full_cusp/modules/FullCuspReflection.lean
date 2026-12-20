import FullCuspMirror
import FullCuspWeights

/-!
# A native extension of the whole graph

The extension is used for ordinary derivatives in a neighborhood of
a terminal point. The value and every ordered partial derivative
through order 12 agree with the limiting jet on the original side.
-/
namespace Cusp.FullMixed
open Set Filter Cartesian SimpleWave Strip Chain StripNorm
open scoped Topology ContDiff
noncomputable section

def mirrorWeights : Mirror.Weights := ⟨weight,weight_moment⟩

variable {period : Fin 2 → ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {ℓ : E →L[ℝ] ℝ}
  {g : Branch.GraphSetup A D Ω f w x₀ ℓ} {hp : ∀ i, 0 < period i}
  {N : ℕ} {τ ξ ρ d Dext T : ℝ} {outer : Set E} {V : Space 2 → E}
  {G : Branch.GraphApproximation g hp N τ ξ ρ d Dext outer T V}


variable (J : G.Graph) {α : List (Cartesian.Index 2)} {t a : ℝ}


def reflectedJet := Mirror.extend mirrorWeights (liftJet J) T

def reflectedGraph := reflectedJet J []

def reflected (x : Coord) : ℝ := (reflectedGraph J x).1.2.1.1

def reflectedPos (x : Coord) : ℝ := (reflectedGraph J x).2

abbrev neighborhood (s T R : ℝ) := box s (Mirror.cap s T) R

theorem reflectedJet_deriv (hw : α.length < 12) {x : Coord}
    (hx : x ∈ neighborhood (Plane.T w x₀-τ) T g.ref.r) :
    HasFDerivAt (reflectedJet J α)
      (assemble (fun j => reflectedJet J (α ++ [j]) x)) x :=
  Mirror.extend_deriv mirrorWeights (liftJet J) hw hx (fun _ hy => liftJet_within J hw hy.1)

theorem reflectedJet_continuous (hw : α.length ≤ 12) :
    ContinuousOn (reflectedJet J α) (neighborhood (Plane.T w x₀-τ) T g.ref.r) :=
  Mirror.extend_continuous mirrorWeights (liftJet J) hw
    ((liftJet_continuous J hw).mono (fun _ h => h.1))

theorem neighborhood_mem {s T R t a : ℝ} (ht : t ∈ Ioc s T) (ha : a ∈ Ioo (-R) R)
    (y : Fin 2 → ℝ) : (t,y,a) ∈ neighborhood s T R := by
  refine ⟨⟨ht.1,?_⟩,mem_univ _,ha⟩
  change t < Mirror.cap s T
  dsimp [Mirror.cap]
  linarith [ht.1,ht.2]

theorem reflectedGraph_regular (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) :
    ContDiffAt ℝ 12 (reflectedGraph J) (t,y,a) := by
  have op : IsOpen (neighborhood (Plane.T w x₀-τ) T g.ref.r) := box_open _ _ _
  have h := regular_of_jet (reflectedJet J) (α := []) (m := 12) op
    (fun _ hw => reflectedJet_continuous J hw)
    (fun _ hw _ hx => reflectedJet_deriv J hw hx) 12 (by decide)
  exact h.contDiffAt (op.mem_nhds (neighborhood_mem ht ha y))

theorem reflectedGraph_mixed (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) (hw : α.length ≤ 12) :
    mixed dir α (reflectedGraph J) (t,y,a) = liftJet J α (t,y,a) := by
  have op : IsOpen (neighborhood (Plane.T w x₀-τ) T g.ref.r) := box_open _ _ _
  have h := mixed_of_jet (reflectedJet J) (α := []) (m := 12) op
    (fun _ hw _ hx => reflectedJet_deriv J hw hx) (neighborhood_mem ht ha y) α
    (by simpa using hw)
  exact h.trans (Mirror.below _ _ (x := (t,y,a)) ht.2)

theorem reflectedGraph_project {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Frame.Q (Fin 2) E × ℝ) →L[ℝ] F)
    (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) (hw : α.length ≤ 12) :
    mixed dir α (fun x => L (reflectedGraph J x)) (t,y,a) = L (liftJet J α (t,y,a)) := by
  have op : IsOpen (neighborhood (Plane.T w x₀-τ) T g.ref.r) := box_open _ _ _
  have h := mixed_of_jet (fun β x => L (reflectedJet J β x)) (α := []) (m := 12) op
    (fun _ hw x hx => by
      apply (L.hasFDerivAt.comp x (reflectedJet_deriv J hw hx)).congr_fderiv
      apply dir_ext
      intro j
      rw [ContinuousLinearMap.comp_apply,assemble_dir,assemble_dir])
    (neighborhood_mem ht ha y) α (by simpa using hw)
  exact h.trans (congrArg L (Mirror.below _ _ (x := (t,y,a)) ht.2))

theorem reflectedGraph_periodic (t a : ℝ) (i : Fin 2) :
    Function.Periodic (fun y => reflectedGraph J (t,y,a))
      (period i • (Pi.single i 1 : Fin 2 → ℝ)) :=
  Mirror.extend_periodic mirrorWeights (liftJet J) (fun u b => liftJet_periodic J [] u b i) T t a

theorem reflectedGraph_value (ht : t ∈ Ioc (Plane.T w x₀-τ) T) (y : Fin 2 → ℝ) (a : ℝ) :
    reflectedGraph J (t,y,a) = liftJet J [] (t,y,a) :=
  Mirror.below mirrorWeights (liftJet J) (x := (t,y,a)) ht.2

theorem reflected_regular (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) :
    ContDiffAt ℝ 12 (reflected J) (t,y,a) :=
  (reflectedGraph_regular J ht ha y).fst.snd.fst.fst

theorem reflected_mixed (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) (hw : α.length ≤ 12) :
    mixed dir α (reflected J) (t,y,a) = (liftJet J α (t,y,a)).1.2.1.1 :=
  reflectedGraph_project J ((ContinuousLinearMap.fst ℝ ℝ _).comp
    ((Frame.G (Fin 2) E).comp (ContinuousLinearMap.fst ℝ _ _))) ht ha y hw

theorem reflected_periodic (t a : ℝ) (i : Fin 2) :
    Function.Periodic (fun y => reflected J (t,y,a))
      (period i • (Pi.single i 1 : Fin 2 → ℝ)) :=
  (reflectedGraph_periodic J t a i).comp (fun z => z.1.2.1.1)

theorem reflected_value (ht : t ∈ Ioc (Plane.T w x₀-τ) T) (y : Fin 2 → ℝ) (a : ℝ) :
    reflected J (t,y,a) = (liftJet J [] (t,y,a)).1.2.1.1 :=
  congrArg (fun z => z.1.2.1.1) (reflectedGraph_value J ht y a)

theorem reflectedPos_regular (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) :
    ContDiffAt ℝ 12 (reflectedPos J) (t,y,a) :=
  (reflectedGraph_regular J ht ha y).snd

theorem reflectedPos_mixed (ht : t ∈ Ioc (Plane.T w x₀-τ) T)
    (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (y : Fin 2 → ℝ) (hw : α.length ≤ 12) :
    mixed dir α (reflectedPos J) (t,y,a) = (liftJet J α (t,y,a)).2 :=
  reflectedGraph_project J (ContinuousLinearMap.snd ℝ _ _) ht ha y hw

theorem reflectedPos_periodic (t a : ℝ) (i : Fin 2) :
    Function.Periodic (fun y => reflectedPos J (t,y,a))
      (period i • (Pi.single i 1 : Fin 2 → ℝ)) :=
  (reflectedGraph_periodic J t a i).comp Prod.snd

theorem reflectedPos_value (ht : t ∈ Ioc (Plane.T w x₀-τ) T) (y : Fin 2 → ℝ) (a : ℝ) :
    reflectedPos J (t,y,a) = (liftJet J [] (t,y,a)).2 :=
  congrArg Prod.snd (reflectedGraph_value J ht y a)

end
end Cusp.FullMixed

#print axioms Cusp.FullMixed.reflectedGraph_regular
#print axioms Cusp.FullMixed.reflectedGraph_mixed
#print axioms Cusp.FullMixed.reflected_periodic
#print axioms Cusp.FullMixed.reflected_mixed
#print axioms Cusp.FullMixed.reflectedPos_mixed

