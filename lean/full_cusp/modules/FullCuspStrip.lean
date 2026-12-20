import FullCuspGlue
import FullCuspCover
import FullCuspModel

/-!
# From regular first-time cuts to a full set of contacts

All clocks share the same physical equation and the same entrance
data. Work on a slightly smaller label interval to apply the derivative
bounds at both endpoints. The minimum spacing for each clock is
constructed directly from its amplitude position. Equality of the
positions on overlaps therefore identifies the reduced spacings.
-/
namespace Cusp.FullAtlas.Cuts
noncomputable section

open Set Cusp.FullCover Cusp.FullLeaves

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (g : Cuts ι 2 E)

/-- Uniform estimates on a smaller, common label strip. -/
structure Geometry where
  r : ℝ
  k : ℝ
  K : ℝ
  a : ℝ
  B : ℝ
  rad : 0 < r
  inner : r < g.R
  convex : 0 < k
  slow : 0 < a
  fast : 0 < B
  ends : ∀ i y, ∀ t ∈ Icc g.b (g.H i y),
    g.P i 2 t y (-r) < 0 ∧ 0 < g.P i 2 t y r
  bend : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Icc (-r) r,
    k ≤ g.P i 3 t y x ∧ g.P i 3 t y x ≤ K
  compress : ∀ i y, ∀ t ∈ Ioo g.b (g.H i y), ∀ x ∈ Icc (-r) r,
    DifferentiableAt ℝ (fun u => g.P i 1 u y x) t ∧
    a ≤ -deriv (fun u => g.P i 1 u y x) t ∧ -deriv (fun u => g.P i 1 u y x) t ≤ B

namespace Geometry

variable {g} (G : Geometry g)

theorem restrict {x : ℝ} (hx : x ∈ Icc (-G.r) G.r) : x ∈ Ioo (-g.R) g.R :=
  ⟨(neg_lt_neg G.inner).trans_le hx.1,hx.2.trans_lt G.inner⟩

def strip (i : ι) : Strip Angles where
  t₀ := g.b
  top := g.H i
  r := G.r
  κ := G.k
  K := G.K
  c := G.a
  C := G.B
  J := g.P i 1
  Ja := g.P i 2
  Jaa := g.P i 3
  Jt := fun t y x => deriv (fun u => g.P i 1 u y x) t
  ordered := g.high' i
  radius := G.rad
  curvature := G.convex
  rate := G.slow
  edges := G.ends i
  label := by
    intro y t ht x hx
    exact ⟨g.pjet i 1 (by decide) y t ht x (G.restrict hx),
      g.pjet i 2 (by decide) y t ht x (G.restrict hx),G.bend i y t ht x hx⟩
  continuous := by
    intro y x _
    exact ((g.cP i 1 (by decide)).comp
      (continuous_id.prodMk (continuous_const (y := (y,x))))).continuousOn
  time := by
    intro y t ht x hx
    have h := G.compress i y t ht x hx
    exact ⟨h.1.hasDerivAt,h.2⟩

def reduced (i : ι) (y : Angles) (t : ℝ) : ℝ := (G.strip i).m t y

theorem terminal (i : ι) (y : Angles) : 0 ≤ G.reduced i y (g.H i y) := by
  have mem := (G.strip i).A_mem ((G.strip i).top_mem y)
  exact g.nonnegative i y _ (Ioo_subset_Icc_self (G.restrict mem))

theorem zero_label (i : ι) (y : Angles) (hz : G.reduced i y (g.H i y) = 0) :
    ∃ x ∈ Ioo (-g.R) g.R, g.P i 1 (g.H i y) y x = 0 := by
  have mem := (G.strip i).A_mem ((G.strip i).top_mem y)
  exact ⟨_,G.restrict mem,hz⟩

theorem reduced_le (i j : ι) (y : Angles) (t : ℝ)
    (hi : t ∈ Icc g.b (g.H i y)) (hj : t ∈ Icc g.b (g.H j y)) :
    G.reduced i y t ≤ G.reduced j y t := by
  have mem := (G.strip j).A_mem (y := y) hj
  have ne := g.P_eq i j y 1 (by decide) t hi hj _ (Ioo_subset_Icc_self (G.restrict mem))
  apply le_trans _ ne.le
  exact (G.strip i).minimum hi mem

theorem reduced_eq (i j : ι) (y : Angles) (t : ℝ)
    (hi : t ∈ Icc g.b (g.H i y)) (hj : t ∈ Icc g.b (g.H j y)) :
    G.reduced i y t = G.reduced j y t :=
  le_antisymm (G.reduced_le i j y t hi hj) (G.reduced_le j i y t hj hi)

theorem reduced_pos (i : ι) (y : Angles) {t : ℝ} (ht : t ∈ Ico g.b (g.H i y)) :
    0 < G.reduced i y t := by
  have mem := (G.strip i).A_mem (y := y) (Ico_subset_Icc_self ht)
  exact g.positive i y t ht _ (Ioo_subset_Icc_self (G.restrict mem))

/-- A zero selected anywhere in the original open label interval
coincides with the minimum on the smaller strip. -/
theorem reduced_contact (i : ι) (y : Angles) (x : ℝ) (hx : x ∈ Ioo (-g.R) g.R)
    (hz : g.P i 1 (g.H i y) y x = 0) : G.reduced i y (g.H i y) = 0 := by
  have top : g.H i y ∈ Icc g.b (g.H i y) := ⟨(g.high' i y).le,le_rfl⟩
  have minimal : IsLocalMin (g.P i 1 (g.H i y) y) x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    rw [hz]
    exact g.nonnegative i y u (Ioo_subset_Icc_self hu)
  have root : g.P i 2 (g.H i y) y x = 0 :=
    minimal.hasDerivAt_eq_zero (g.pjet i 1 (by decide) y _ top x hx)
  have strict : StrictMonoOn (g.P i 2 (g.H i y) y) (Ioo (-g.R) g.R) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun a ha => (g.pjet i 2 (by decide) y _ top a ha).continuousAt.continuousWithinAt)
    intro a ha
    rw [(g.pjet i 2 (by decide) y _ top a (interior_subset ha)).deriv]
    exact g.curvature i y a (interior_subset ha)
  have eq : (G.strip i).A (g.H i y) y = x :=
    strict.injOn (G.restrict ((G.strip i).A_mem (y := y) top)) hx
      (((G.strip i).stationary (y := y) top).trans root.symm)
  change g.P i 1 (g.H i y) y ((G.strip i).A (g.H i y) y) = 0
  rw [eq,hz]

end Geometry

variable {g}

/-- One untilted sheet and a family of tilted first-time problems.
For any proposed center y and slope p there need only be some contact
at a position move y z, where z is not prescribed.

The test function M represents the reduced spacing in the sine chart.
Its time derivative and second directional derivatives are tested only
on the terminal sheet of the individual clock. -/
structure ClockData (G : Geometry g) where
  κ : ℝ
  lo : ℝ
  hi : ℝ
  μ : ℝ
  η : ℝ
  radius : 0 < κ
  small : κ ≤ 1/12
  positive : 0 < lo
  order : lo ≤ hi
  narrow : hi < lo*(1+κ/20)
  rate : 0 < μ
  error : η < μ*(lo/2)*κ
  base : ι
  flat : ∀ y, g.H base y = lo
  slack : ∀ y, g.P base 1 lo y 0 ≤ G.a*(hi-lo)
  cut : Angles → Slope → ι
  move : Angles → Angles → Angles
  origin : ∀ y, move y 0 = y
  s : Angles → Slope → ℝ
  clock : ∀ y p, ‖p‖ ≤ κ → ∀ z,
    g.H (cut y p) (move y z) = height (qCos κ) vSin (s y) p z
  touch : ∀ y p, ‖p‖ ≤ κ → ∃ z, (∀ i, |z i| ≤ Real.pi) ∧
    ∃ x ∈ Ioo (-g.R) g.R, g.P (cut y p) 1
      (g.H (cut y p) (move y z)) (move y z) x = 0
  jets : ∀ y p, ‖p‖ ≤ κ → ∃ M : Well.Space → ℝ,
    (∀ z : Angles, (∀ i, 1/5 ≤ Real.cos (z i)) →
      M (g.H (cut y p) (move y z),Well.coords z) =
        G.reduced (cut y p) (move y z) (g.H (cut y p) (move y z))) ∧
    (∀ z, Well.inWell z → 0 ≤ M (Well.point κ (s y p) p z)) ∧
    (∀ z, Well.inWell z → Well.Jet M κ (s y p) μ η p z)

namespace ClockData

variable {G : Geometry g} (h : ClockData G)

def m (y : Angles) (p : Slope) (z : Angles) : ℝ → ℝ :=
  G.reduced (h.cut y p) (h.move y z)

def m₀ (y z : Angles) : ℝ → ℝ := G.reduced h.base (h.move y z)

theorem baseline (y : Angles) :
    Baseline (qCos h.κ) vSin (h.s y) (h.m y) (h.m₀ y) h.κ h.lo h.hi g.b G.a := by
  have start : g.b < h.lo := (g.high' h.base y).trans_eq (h.flat y)
  refine ⟨h.order,start,?_,?_,?_,?_⟩
  · intro z
    rw [← h.flat (h.move y z)]
    exact (G.strip h.base).m_continuous (h.move y z)
  · intro z t ht
    exact G.reduced_pos h.base _ ⟨ht.1.le,ht.2.trans_eq (h.flat _).symm⟩
  · intro z
    have live : h.lo ∈ Icc g.b (g.H h.base (h.move y z)) :=
      ⟨start.le,(h.flat _).ge⟩
    exact ((G.strip h.base).minimum (y := h.move y z) live
      (G.strip h.base).zero_mem).trans (h.slack _)
  · intro p hp z t t₁ t₂ t₃
    exact G.reduced_eq _ _ _ _ ⟨t₁.le,(t₂.trans_eq (h.clock y p hp z).symm).le⟩
      ⟨t₁.le,(t₃.trans_eq (h.flat _).symm).le⟩

theorem incoming (y : Angles) (c : Slope → Angles)
    (touch : ∀ p, ‖p‖ ≤ h.κ →
      h.m y p (c p) (height (qCos h.κ) vSin (h.s y) p (c p)) = 0) :
    Incoming (qCos h.κ) vSin (h.s y) c (h.m y) h.κ g.b G.a G.B := by
  refine ⟨G.slow,G.fast,?_,?_,?_,?_,touch,?_⟩
  · intro p hp z
    rw [← h.clock y p hp z]
    exact g.high' _ _
  · intro p hp z
    rw [← h.clock y p hp z]
    exact (G.strip (h.cut y p)).m_continuous (h.move y z)
  · intro p hp z
    rw [← h.clock y p hp z]
    intro t ht
    exact (G.strip (h.cut y p)).m_increment ht
      ((G.strip (h.cut y p)).top_mem (h.move y z)) ht.2
  · intro p hp z
    rw [← h.clock y p hp z]
    exact G.terminal _ _
  · intro p hp r hr z t t₁ t₂ t₃
    exact G.reduced_eq _ _ _ _ ⟨t₁.le,(t₂.trans_eq (h.clock y p hp z).symm).le⟩
      ⟨t₁.le,(t₃.trans_eq (h.clock y r hr z).symm).le⟩

theorem select_contacts (y : Angles) :
    ∃ c : Slope → Angles, (∀ p, ‖p‖ ≤ h.κ → ∀ i, |c p i| ≤ Real.pi) ∧
      WellJets h.κ h.η h.μ (h.s y) c (h.m y) := by
  classical
  let c : Slope → Angles := fun p =>
    if hp : ‖p‖ ≤ h.κ then (h.touch y p hp).choose else 0
  refine ⟨c,?_,?_,?_⟩
  · intro p hp
    rw [show c p = _ from dif_pos hp]
    exact (h.touch y p hp).choose_spec.1
  · intro p hp
    obtain ⟨x,hx,hz⟩ := (h.touch y p hp).choose_spec.2
    rw [← h.clock y p hp _,show c p = _ from dif_pos hp]
    exact G.reduced_contact _ _ _ hx hz
  · intro p hp
    obtain ⟨M,val,pos,jets⟩ := h.jets y p hp
    refine ⟨M,?_,pos,jets⟩
    intro z hz
    rw [← h.clock y p hp _]
    exact val z hz

end ClockData

/-- Every transverse point occurs at a first contact in some clock. -/
theorem cover_contacts (g : Cuts ι 2 E) (G : Geometry g) (h : ClockData G) :
    g.Covered := by
  intro y
  obtain ⟨c,rep,jets⟩ := h.select_contacts y
  have sp := (h.incoming y c jets.touch).spacing (h.baseline y)
  obtain ⟨p,hp,center,_⟩ := cover_from_jets h.radius h.small h.positive h.narrow sp
    h.rate h.error rep jets
  have actual := jets.touch p hp.le
  rw [← h.clock y p hp.le _] at actual
  unfold ClockData.m at actual
  rw [center,h.origin] at actual
  exact ⟨h.cut y p,G.zero_label _ _ actual⟩

end
end Cusp.FullAtlas.Cuts
#print axioms Cusp.FullAtlas.Cuts.cover_contacts
