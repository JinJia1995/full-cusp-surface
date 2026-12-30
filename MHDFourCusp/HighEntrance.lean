import MHDFourCusp.SmallOrderChoice
import MHDFourCusp.HighAffine
import MHDFourCusp.HighPlaneBounds

/-!
# Returning to the original pressure coordinates at every point of a cell

The actual and reference labels need not coincide. We evaluate both jets
at the same physical event. First we undo the dilation in all derivatives,
then we use the uniform reference estimates. The absolute position can
grow with the reference time. Only positive orders of position enter
the energy.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.CartesianEnergy (Localized SmallData)
open MHD.PressureWord

open MHD.PressureWord.SmallCoefficient (Low)

namespace Dilation

variable {n : ℕ} {B : Box} {f : PressureRows.Chart} {A V W M K κ₁ : ℝ}

structure AtLabel (ε : ℝ) (n : ℕ) (f : PressureRows.Chart) (z : Space 2)
    (w : Reference ε 1 R U τ a x i) (p : Space 2) : Prop where
  same : f.graph z = w.base (planeProj p) (FullAtlas.transverse p)
  spacing : 0 < w.J (planeProj p)
  packed : ∀ α : Word, α.length ≤ n →
    ‖jet α (state f) z - jet α (planeState w ∘ planeProj) p‖ ≤ ε^60
  relative : ∀ α : Word, α.length ≤ n →
    ‖convert ε (w.J (planeProj p))
      (jet α (state f) z - jet α (planeState w ∘ planeProj) p)‖ ≤ ε^110
  position : ∀ α : Word, α.length ≤ n+1 →
    ‖jet α f.Φ z - jet α (w.Φ ∘ planeProj) p‖ ≤ ε^110

structure Ordinary (f : PressureRows.Chart) (z : Space 2) (n : ℕ) (A : ℝ) : Prop where
  packed : ∀ α : Word, α.length ≤ n → ‖jet α (state f) z‖ ≤ A
  position : ∀ α : Word, α.length ≤ n+1 → 0 < α.length → |jet α f.Φ z| ≤ A

theorem JetDifference.precision {c : Sample i ρ L V} (h : JetDifference c n W)
    (hW : W * c.ε^3 ≤ 1) : AtLabel c.ε n c.f c.target c.w c.p := by
  have cut (k : ℕ) : W * c.ε^(k+3) ≤ c.ε^k := by
    rw [Nat.add_comm,pow_add,← mul_assoc]
    exact mul_le_of_le_one_left (pow_pos c.pos _).le hW
  exact ⟨c.graph.trans (c.G_base _),c.J_pos,fun α hα => (h.packed α hα).trans (cut 60),
    fun α hα => (h.weighted α hα).trans (cut 110),
    fun α hα => (h.position α hα).trans (cut 110)⟩

theorem AtLabel.ordinary {c : Sample i ρ L V} (h : AtLabel c.ε n c.f c.target c.w c.p)
    (g : PlaneBound c n A) : Ordinary c.f c.target n (1+A) := by
  constructor
  · intro α hα
    exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add
      ((h.packed α hα).trans (pow_le_one₀ c.pos.le c.small)) (g.packed α hα))
  intro α hα hp
  rw [← Real.norm_eq_abs]
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add
    ((h.position α hα).trans (pow_le_one₀ c.pos.le c.small)) (g.position α hα hp))

structure Test (i : Family) (ρ L V r ε A : ℝ) (n : ℕ) : Prop where
  bound : ∀ c : Sample i ρ L V, c.ε = ε → c.r = r → n+4 ≤ c.N → 320+206*n ≤ c.q →
    AtLabel c.ε n c.f c.target c.w c.p ∧ Ordinary c.f c.target n A

theorem high_test (i : Family) (n : ℕ) (ρ L V : ℝ) (hr : 0 < r) :
    ∃ A ≥ (1:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), Test i ρ L V r ε A n := by
  obtain ⟨W,_,hW⟩ := graph_difference i n ρ L V r hr
  obtain ⟨M,hM,S,hS,hb⟩ := plane_bounds i ρ L V n
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ), W * ε^3 < 1 :=
    (continuousAt_const.mul (continuousAt_id.pow 3)).eventually_lt continuousAt_const (by simp)
  refine ⟨1+M,le_add_of_nonneg_right (zero_le_one.trans hM),?_⟩
  filter_upwards [hW,hS,eventually_nhdsWithin_of_eventually_nhds hh] with ε hd hε hw
  refine ⟨fun c he h₀ hN hq => ?_⟩
  have hf := (hd c he h₀ hN hq).precision (by rw [he]; exact hw.le)
  exact ⟨hf,hf.ordinary (hb c (by rw [he]; exact hε))⟩

structure Measured (B : Box) (f : PressureRows.Chart) (w : Reference ε 1 R U τ a x i)
    (n : ℕ) (A : ℝ) : Prop where
  large : 1 ≤ A
  regular : B.On (fun z => Ordinary f z n A)
  comparison : B.On (fun z => ∃ p, AtLabel ε n f z w p)

theorem Test.apply (p : Test i ρ L V r ε A n) (hA : 1 ≤ A)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hN : n+4 ≤ N) (hq : 320+206*n ≤ q) (hV : ∃ Z, Regional.Control ε Z V)
    (hf : L*ε < (fixedSelection i).r) (hw : δ ≤ ρ/4) (fit : Fits ε (τ i) δ B)
    (c : Cell q ρ L κ M K B u w) :
    Measured B (chart u w ρ) w n A := by
  have test (s : ℝ) (hs : s ∈ interior (Times ε τ i)) (l : ℝ) (hl : |l| < ρ/2) (y : Y 2)
      (hp : AtPoint q ρ L κ M u w (event s l y)) :
      Ordinary (chart u w ρ) (event s l y) n A ∧
      ∃ v, AtLabel ε n (chart u w ρ) (event s l y) w v := by
    let e : Sample i ρ L V :=
      ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,s,l,y,h,g,hg,by omega,hV,hs,hl,
        hp.smooth,hp.gap,hf⟩
    have ht := p.bound e rfl rfl hN hq
    exact ⟨ht.2,e.p,ht.1⟩
  have both : B.On (fun z => Ordinary (chart u w ρ) z n A ∧
      ∃ v, AtLabel ε n (chart u w ρ) z w v) := by
    intro s hs z hz
    have ht : s ∈ interior (Times ε τ i) := by
      rw [Times,interior_Icc]
      exact ⟨by linarith only [fit.start,hs.1,h.time.short],hs.2.trans_lt fit.stop⟩
    have hp := c.points s hs z hz
    rw [ClockVariation.space_event] at hp ⊢
    exact test s ht _ (inner_label g.size.1 (abs_le.mp ((fit.labels hz).trans hw))) _ hp
  exact ⟨hA,fun s hs z hz => (both s hs z hz).1,fun s hs z hz => (both s hs z hz).2⟩

namespace Measured
variable (h : Measured B f w n A)
include h

theorem slices (hn : 0 < n) (s : ℝ) (hs : s ∈ Icc B.start B.stop) :
    Hierarchy.sliceBound B f n A s := by
  intro α hα z hz
  have hp := (Hierarchy.mem_positive hn).mp hα
  have v := h.regular s hs z hz
  exact ⟨v.packed α hp.2,v.position α (hp.2.trans (Nat.le_succ n)) hp.1⟩

theorem interior : Interior B f n A :=
  fun s hs z hz α _ hα => (h.regular s hs z hz).packed α (by omega)

theorem edge (hn : 0 < n) (δ : ℝ) : Edge B f δ n A := edge_of_slice (h.slices hn) δ

theorem second (hn : 2 ≤ n) : Second B f A :=
  fun s hs z hz i j => (h.regular s hs z hz).packed [i,j] hn

end Measured

end Dilation

end MHDFourCusp.Terminal.EntranceCell
end
