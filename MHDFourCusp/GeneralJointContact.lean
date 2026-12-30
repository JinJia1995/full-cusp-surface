import MHDFourCusp.GeneralLiftContact
import MHDFourCusp.JoinPlane

/-!
# Four terminal rectangles on one physical development

Take the upper envelope of the four lifted roofs and use the same
field on every one of them. The common solution attains all principal
labels. For each family a positive lower bound on its own rectangle
would force the full delayed time to be attained as a limiting time.
-/

set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background X α)
open PlaneFlow (Point Below Slope)
open Regional (Attained unionTop unionTop_slope le_unionTop below_unionTop)
open Interaction (spacing)
open scoped ContDiff

theorem eventually_large {u : ℝ} (hu : 0 < u) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), C < u/ε := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε < u :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with ε hε he
  exact (lt_div_iff₀ he).mpr hε

theorem join_covered {b ε B : ℝ} {φ : ℝ → State} {F : Family → ℝ → ℝ}
    (h₁ : ∀ i, Slope (F i)) (h₂ : ∀ i x, 0 < F i x) (h₃ : ∀ i x, F i x ≤ B)
    (h₄ : ∀ i z, Below (F i) z → covered b φ ε z) :
    Slope (unionTop F) ∧ (∀ x, 0 < unionTop F x) ∧ (∀ x, unionTop F x ≤ B) ∧
      (∀ z, Below (unionTop F) z → covered b φ ε z) := by
  refine ⟨unionTop_slope h₁,fun x =>
    (h₂ .leftFast x).trans_le (le_unionTop F .leftFast x),?_,?_⟩
  · intro x
    rw [unionTop,Finset.sup'_le_iff]
    exact fun i _ => h₃ i x
  · intro z hz
    obtain ⟨i,hi⟩ := below_unionTop.mp hz
    exact h₄ i z hi

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A s : ℝ}

theorem joint_contact (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) :
    let d := fun p i => timingData (hb p) (hm p) i
    ∃ L > (0:ℝ), ∃ K : Set State, IsCompact K ∧ K ⊆ zone ∧
      ∀ δ > (0:ℝ), ∀ W > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p,
      ∃ T U, ∃ (t : Family → ℝ), Patch (b p) (φ p) ε T U ∧ Background T U (b p) K ∧
        (∀ x, T x ≤ L/ε) ∧ ∀ i,
          s ≤ (d p i).time ε - δ ∧
          t i ∈ Ioc ((d p i).time ε - δ) ((d p i).time ε + δ) ∧
          (∀ x, |x-(d p i).position ε| ≤ W → t i ≤ T x) ∧
          (∀ y x, y ∈ Ico 0 (t i) → |x| ≤ A → Attained T U i y x) ∧
          (∀ m > (0:ℝ), (∀ q ∈ Ico ((d p i).time ε - δ) (t i) ×ˢ Icc (-A) A,
            m ≤ spacing (X U i) q) → (d p i).time ε + δ ≤ t i) := by
  intro d
  have h := fun p => (hm p).profile
  obtain ⟨η,hη,early⟩ := reached_plateaus hb hc hm hf hd hs ha ht
  let L := 2/η+1
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨K,hk,hz,merge⟩ := canonical hb hc h hf hd hs hl
  obtain ⟨C,hC,bands⟩ := displacement_bound hb hc h hf hd hs ha ht hl.le
  obtain ⟨M,hM,offset⟩ := offset_bound hb hc hm hf hs
  refine ⟨L,hl,K,hk,hz,?_⟩
  intro δ hδ W hW
  let w := max W (C+2*δ+M+A)
  have hw := hW.trans_le (le_max_left W (C+2*δ+M+A))
  obtain ⟨k,hkw,g,hg,hgs,gb,core,tail⟩ := bump_exists hδ hw
  have hη' : 0 < η/2 := by positivity
  filter_upwards [early δ hδ,merge,bands,last_at_center hb hc h hf hd hs ha ht hl.le hδ,
    eventually_large hη' s,eventually_large hη' δ,
    eventually_large hη' (2*(k+C+A+2*δ+M)),
    eventually_large (show 0 < η/4/2 by positivity) k,
    eventually_large zero_lt_one (2*δ),self_mem_nhdsWithin]
    with ε roof glue band last late delay far wide room he
  have he' : 0 < ε := he
  intro p
  obtain ⟨R,hR,_,reach,low⟩ := roof p
  obtain ⟨U,unite⟩ := glue p
  let m := min 1 (η*δ/2) * ε
  have positive : 0 < m := by unfold m; positivity
  have cap (x) : R x + 2*δ ≤ L/ε := by
    unfold L
    rw [add_div]
    exact add_le_add (hR.bounds x).2 room.le
  have time (i) : η/2/ε ≤ (d p i).time ε - δ :=
    (hR.bounds ((d p i).position ε)).1.trans_eq
      (hR.plateau i _ (by rw [sub_self,abs_zero]; positivity))
  have flat (i) (x) (hx : |x-(d p i).position ε| ≤ k) :
      R x = (d p i).time ε - δ := hR.plateau i x (hx.trans wide.le)
  have stages (i) := last p i ((d p i).time ε) (d p i).ξ C M k m R g
    positive hR.smooth hR.slope (fun x => delay.trans_le (hR.bounds x).1) cap
    (by obtain ⟨B,hB⟩ := hR.tail; exact ⟨B,_,hB⟩) (flat i) hg hgs gb tail
    (offset i p) (far.trans_le (time i)) reach
    (fun T V hV z hz ht cap j hj => (low T V hV z hz ht cap j hj).2) (band p)
  choose θ hθ upper using stages
  let F := fun i => raised R g ((d p i).position ε) δ (θ i)
  let t := fun i => liftedTime ((d p i).time ε) δ (θ i)
  obtain ⟨slope,pos,top,cover⟩ := join_covered (F := F)
    (fun i => (upper i).1) (fun i => (upper i).2.1)
    (fun i => (upper i).2.2.1) (fun i => (upper i).2.2.2.1)
  obtain ⟨patch,bg⟩ := unite _ slope pos top cover
  refine ⟨unionTop F,U,t,patch,bg,top,?_⟩
  intro i
  have plateau (x) (hx : |x-(d p i).position ε| ≤ w) : t i ≤ unionTop F x := by
    refine le_trans (le_of_eq ?_) (le_unionTop F i x)
    exact (raised_plateau (fun y hy => flat i y (hy.trans hkw.le)) core _ _ hx).symm
  refine ⟨late.le.trans (time i),lifted_range hδ (hθ i),
    fun x hx => plateau x (hx.trans (le_max_left _ _)),?_,?_⟩
  · intro y x hy hx
    refine attained_plateau bg hw plateau hδ (hθ i) hy hx (le_max_right _ _) ?_
    intro z hbelow htime
    exact center_band ((abs_c i (hb p)).le.trans (by norm_num)) (offset i p)
      htime (band p _ _ patch _ hbelow (hbelow.2.le.trans (top _)) i)
  · have u := upper i
    have patch' := (unite (F i) u.1 u.2.1 u.2.2.1 u.2.2.2.1).1
    exact u.2.2.2.2 U patch'

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.joint_contact
