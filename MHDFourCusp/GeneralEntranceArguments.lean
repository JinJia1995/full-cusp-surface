import MHDFourCusp.GeneralEntranceCancel

/-!
# The two inputs to the tilted eigenvector
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryArguments) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Axis Slopes)

def baseAt (s : Σ₁) := s.basic ∘ s.returnMap
def planarArgs (s : Σ₁) (y : Point) : Args := (s.baseAt y,0)
def tiltedArgs (s : Σ₁) (y : Point) : Args := (s.resolved y,fun u => s.cross u y)

theorem baseAt_words {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₁ : 1 ≤ k) :
    SmoothJetBound target j (baseAt : Σ₁ → Point → State) :=
  transfer hk hN hn hJ h₁ (shorter base_words hN)

theorem planar_words {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₁ : 1 ≤ k) :
    SmoothJetBound target j (planarArgs : Σ₁ → Point → Args) :=
  (baseAt_words hk hN hn hJ h₁).prod (SmoothJetBound.const (0 : Slopes))

theorem tilted_words {j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (tiltedArgs : Σ₁ → Point → Args) :=
  (resolved_words (by omega) (by omega) hn hJ h₂).prod
    (SmoothJetBound.pi (fun u => cross_words hk hN hn hJ h₂ u))

theorem pulled_error {a j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (ha : a ≤ n)
    (hn : 1 ≤ n) (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y =>
      (s.ε^a)⁻¹ • (s.resolved y - s.baseAt y)) := by
  apply (transfer hk hN hn hJ (by omega) (difference (c := c) (i := i) (B := B) hk hN ha)).germ
  intro s
  filter_upwards [s.resolved_eq h₂] with y hy
  rw [hy]
  rfl

theorem argument_error {a j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y =>
      (s.ε^a)⁻¹ • (s.tiltedArgs y - s.planarArgs y)) := by
  have h : SmoothJetBound target j (fun (s : Σ₁) y =>
      (s.ε^a)⁻¹ • (s.resolved y - s.baseAt y)) :=
    pulled_error (by omega) (by omega) (by omega) (by omega) hJ h₂
  apply (h.prod (SmoothJetBound.pi (fun u => cross_scaled hk hN ha hJ h₂ u))).germ
  intro s
  filter_upwards with y
  simp only [tiltedArgs,planarArgs,Prod.mk_sub_mk,sub_zero]
  rfl

theorem vector_error {S : Type} {σ : S → Σ₁} {K : Set Args} {g : Args → State}
    {a j : ℕ} (hk : j+1 ≤ k) (hN : j ≤ N) (ha : a+1 ≤ n) (hJ : 1 < J) (h₂ : 2 ≤ k)
    (hK : IsCompact K) (hc : Convex ℝ K) (hg : ∀ w ∈ K, ContDiffAt ℝ ∞ g w)
    (ht : ∀ s, (σ s).tiltedArgs (σ s).target ∈ K)
    (hp : ∀ s, (σ s).planarArgs (σ s).target ∈ K) :
    SmoothJetBound (target ∘ σ) j (fun s y =>
      ((σ s).ε^a)⁻¹ • (g ((σ s).tiltedArgs y) - g ((σ s).planarArgs y))) :=
  smooth_difference hK hc (resample (tilted_words hk hN (by omega) hJ h₂) σ)
    (resample (planar_words (by omega) (by omega) (by omega) hJ (by omega)) σ)
    ht hp (resample (argument_error hk hN ha hJ h₂) σ) hg

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.baseAt_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.planar_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.tilted_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.pulled_error
#print axioms MHDFourCusp.MHD.General.Entry.Sample.argument_error
#print axioms MHDFourCusp.MHD.General.Entry.Sample.vector_error
