import MHDFourCusp.GeneralPlaneFour
import MHDFourCusp.GeneralPlaneBefore
import MHDFourCusp.GeneralPlaneMarch

/-!
# Every smooth subgraph avoiding the four contacts can be reached

The same width works for all parameters in the compact family.
The distance to contact need not be uniform. It determines a positive
step for the particular homotopy after the datum and graph are fixed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10300
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneFlow (Slope Below)
open PlaneRays (Background)
open scoped ContDiff

def ReachBelow (b : ℝ) (φ : ℝ → State) (ε W L : ℝ) (t x : Family → ℝ) : Prop :=
  ∀ G : ℝ → ℝ, ContDiff ℝ ∞ G → Slope G → (∀ y, 0 < G y) →
    (∃ D c, ∀ y, D ≤ |y| → G y = c) → (∀ y, G y ≤ L/ε) →
    (∀ i y, |y-x i| ≤ W → G y ≤ t i) → (∀ i, G (x i) < t i) → Reached b φ ε G

/-- With a vertical buffer, every principal ray stays a definite
time away from its own contact. -/
theorem time_on_plateau {u v t y x a A W B D h : ℝ} {H : ℝ → ℝ}
    (slope : Slope H) (wall : ∀ z, |z-x| ≤ W → H z ≤ t)
    (hv : |v| ≤ 2) (hw : D+A+B ≤ W) (hx : |x-v*t| ≤ B)
    (ha : |a| ≤ A) (drift : |y-(a+v*u)| ≤ D) (hh : 0 < h) (inside : u+h ≤ H y) :
    h ≤ 2*(t-u) := by
  have prior := before_plateau slope wall hv hw hx ha drift
    ((lt_add_of_pos_right u hh).trans_le inside)
  let z := y-v*(u-t)
  have hz : |z-x| ≤ W := by
    rw [show z-x = (y-(a+v*u))+a-(x-v*t) by unfold z; ring]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add drift ha)) hx).trans hw)
  have dist : |y-z| ≤ 2*(t-u) := by
    rw [show y-z = v*(u-t) by unfold z; ring,abs_mul,abs_sub_comm u,
      abs_of_nonneg (sub_nonneg.mpr prior.le)]
    exact mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr prior.le)
  linarith only [inside,slope y z,wall z hz,dist]

def TimeBelow (b : ℝ) (φ : ℝ → State) (ε A W L : ℝ) (t x : Family → ℝ) : Prop :=
  ∀ T U, Patch b φ ε T U → ∀ G, Slope G → (∀ y, G y ≤ L/ε) →
    (∀ i y, |y-x i| ≤ W → G y ≤ t i) →
    ∀ z, Below T z → ∀ h > (0:ℝ), z.1+h ≤ G z.2 →
      ∀ i, |PlaneRays.α U i z| ≤ A → h ≤ 2*(t i-z.1)

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A s : ℝ}

theorem reach_with_time (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) :
    ∃ L > (0:ℝ), ∃ K : Set State, IsCompact K ∧ K ⊆ zone ∧
    ∃ E > (0:ℝ), ∃ W > (0:ℝ), ∀ δ > (0:ℝ), ∃ r₀ > (0:ℝ), ∃ C > (0:ℝ),
      ∀ r > (0:ℝ), r ≤ r₀ → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p,
      ∃ R U t y x, FourPlane (b p) (φ p) (timingData (hb p) (hm p))
        A s W L E δ r C ε K R U t y x ∧ TimeBelow (b p) (φ p) ε A W L t x ∧
        ReachBelow (b p) (φ p) ε W L t x := by
  obtain ⟨L,hL,K,hK,hz,E,hE,all⟩ := four_plane hb hc hm hf hd hs ha ht
  let h := fun p => (hm p).profile
  obtain ⟨B,hB,drift⟩ := displacement_bound hb hc h hf hd hs ha ht hL.le
  obtain ⟨M,hM,offset⟩ := offset_bound hb hc hm hf hs
  have hp : 0 < A := by linarith only [hd,ha]
  have htime : 0 < s := by linarith only [hp,ht]
  let W := B+A+(M+2)
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨w,hw,compact,_,zone',tube⟩ := convex_tube
  have capB := capped_background hb hc h hf hd hs compact zone' hw tube hL.le
  have step := graph_gain hb hc h hf hd hs ha ht hL.le
  have init := graph_start hb h hf hs
  refine ⟨L,hL,K,hK,hz,E,hE,W,hW,?_⟩
  intro δ hδ
  obtain ⟨r₀,hr₀,C,hC,faces⟩ := all δ hδ
  refine ⟨r₀,hr₀,C,hC,?_⟩
  intro r hr hsmall
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [faces r hr hsmall W hW,drift,capB,step,init,
    small.filter_mono nhdsWithin_le_nhds] with ε get move bg gain start le p
  obtain ⟨R,U,t,y,x,plane⟩ := get p
  refine ⟨R,U,t,y,x,plane,?_⟩
  have speed (i) : |c (b p) i| ≤ 2 := (abs_c i (hb p)).le.trans (by norm_num)
  have hx (i) : |x i-c (b p) i*t i| ≤ M+2 := by
    have cost := (plane.face i).location
    exact (impact_offset (speed i) (offset i p) cost).trans (by linarith only [le])
  constructor
  · intro T V patch G slope upper wall z hz h hh inside i label
    have len : z.1 ≤ L/ε :=
      (le_add_of_nonneg_right hh.le).trans (inside.trans (upper _))
    exact time_on_plateau slope (wall i) (speed i) le_rfl (hx i)
      label (move p T V patch z hz len i) hh inside
  have valid (P V) (v : Patch (b p) (φ p) ε P V) :
      ∃ S K', Background S V (b p) K' ∧ ∀ z, Below P z → z.1 ≤ L/ε → Below S z := by
    obtain ⟨slope,pos,initial,sol,reg⟩ := v
    obtain ⟨ok,_,sub⟩ := bg p P V slope pos initial sol reg
    exact ⟨_,_,ok,sub⟩
  have march : March (b p) (φ p) ε A s L := gain p
  intro G smooth slope pos flat upper wall avoid
  exact march.reach (start p) smooth slope pos flat upper
    (plane.lower htime le_rfl speed hx (move p) valid slope upper wall avoid)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.reach_with_time
#print axioms MHDFourCusp.MHD.General.time_on_plateau
