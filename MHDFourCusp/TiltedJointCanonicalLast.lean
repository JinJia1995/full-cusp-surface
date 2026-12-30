import MHDFourCusp.TiltedJointPhysicalCenter
import MHDFourCusp.TiltedJointPackedLast

/-!
# Last spacing and traces on the canonical tilted cell

Every compact positive prefix uses the same entrance, order, cutoff
and price. Its energy bound pays for the uncut integral on the *same*
prefix. The coefficient test is static on the fixed region; membership
in that region is proved by first contact. The endpoint in the indexing
box fixes the spatial cell only:
no chart value, local regularity or continuation at zero spacing is used.
-/
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (Chart Axis dy db Eigen)
open Divergence (dt)
open LowerMaterial
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace narrow_incoming restrictFace)
open Recovery.Product (pulledPositionJet)
open scoped ContDiff

/-- The trace is in physical units, without rescaling the residual.
The spacing, the minimum and the derivatives all use the given field. -/
structure CanonicalLast (k : Cut) (b : Box) (i : Family) (ε T B₀ : ℝ) (K : Set Q) : Prop where
  near : ∀ s ∈ Ico 0 T, ∀ z : Cell b,
    ∀ᶠ x in 𝓝 (event s z), ContDiffAt ℝ ∞ (state k.q ∘ k.F) x
  last : ∃ G, LastSpacing i ε 0 T (cutLevel b (k.q.J ∘ k.F)) (cutMinimum b (k.q.J ∘ k.F)) G
  trace : ∀ β : Word, β.length ≤ 12 → ∃ g : Cell b → Q, Continuous g ∧
    TendstoUniformly (fun s (z : Cell b) => jet β (state k.q ∘ k.F) (event s z)) g (𝓝[<] T) ∧
    (∀ s ∈ Ico 0 T, ∀ z, ‖g z - jet β (state k.q ∘ k.F) (event s z)‖ ≤ (B₀+1)*(T-s)) ∧
    ∀ z, ‖g z - jet β (state k.q ∘ k.F) (event 0 z)‖ ≤ ε^5
  center : ∀ s ∈ Ico 0 T, ∀ z : Cell b, k.normalizedTrace ε (event s z) ∈ K
  germs : ∀ s ∈ Ico 0 T, ∀ z : Cell b, k.Germs (event s z)

/-- The continuation argument can use the full uncut estimate, at
the same order and with the same energy weights. Its bound is common to the
entire half-open prefix. -/
def RestartMass (k : Cut) (b : Box) (ε T : ℝ) : Prop :=
  ∃ E : ℝ, ∀ s ∈ Ico 0 T,
    PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state k.q ∘ k.F)
      (pulledPositionJet k.q k.F) k.N ε E s

/-- The only continuation input is for a strictly positive spacing
floor, within the physical horizon. In particular no uniform positive
floor, terminal extension, or bound on a trial energy is assumed. -/
theorem canonical_last_family (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (M L E Y : ℝ), 0 < E → 0 ≤ Y → StripNorm.UniformTest (symbols e) Top.form K M L →
    ∃ E₀ J : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ ψ, Ξ.Mem ψ →
    (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
    (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    (∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j)) →
    ∀ (B : Box) (q : Chart) (T : ℝ) (hT : 0 < T) (r₁ r₂ : ℝ) (S : Set ℝ),
      let k := canonicalCut q B t ψ cut N ν₀ ε
      let b := entryBox hr hT.le
      let m := cutMinimum b (q.J ∘ k.F)
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) →
      (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) →
      (∀ z ∈ Icc B.lo B.hi, let p := event B.start z
        SmallCoefficient.Low q p ε D ∧ dist (q.U p) MHD.rest ≤ r/2 ∧ ‖(state q p).2.1.2‖ ≤ 1/2) →
      (∀ u (hu : u ∈ Ico 0 T), let b' := entryBox hr hu.1
        b'.On (fun x => ∀ᶠ y in 𝓝 x, Smooth q (k.F y)) ∧
        k.CollarJets b' Y ∧ (k.EntryBend b' ε ∨ k.WallSigns b' ∨ k.ExteriorJets b' ε ρ (V+1))) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E →
      (∀ s ∈ Ico 0 T,
        PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state q ∘ k.F)
          (pulledPositionJet q k.F) N ε E₀ s) ∧
      (∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
        ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) ∧
      (∀ J₀ : ℝ, J₀ = J ∨ (ψ = 0 ∧ J₀ = K₀) → ∀ z : Cell b,
        |(jet [none] (state q ∘ k.F) (event 0 z)).2.1.1 + ε*i.k| ≤ J₀*ε^2) ∧
      m 0 ≤ (51/50)*i.k*ε^51 ∧
      (T ∈ upperBounds S →
      (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ m s) →
        k.RestartMass b ε T →
        (∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
          ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) →
        ∃ v ∈ S, T < v) →
      k.CanonicalLast b i ε T B₀ K) := by
  obtain ⟨G,_,hG⟩ := entry_profile_bound_family Ξ d
  obtain ⟨r₀,hr₀,hspeed⟩ := material_speed_radius
  obtain ⟨r,hr,n,hn,cal⟩ := canonical_center_family i e t Ξ reg hΩ ht hb hy
    hD hV hρ hd
  refine ⟨min r r₀,lt_min hr hr₀,n,hn,?_⟩
  intro N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  obtain ⟨w,_,wK,_,prices⟩ := cal N hN B₀ hB
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,win⟩ := prices δ G₀ L₁ H₁ Λ K₀ hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY hTest
  obtain ⟨Q₀,pos⟩ := win M L E Y hE hY
  let H := (51/50:ℝ)*i.k
  let η := collarFloor i (Δ/2)
  let K' := (1+G)*K₀ + G*i.k
  let E₀ := uncutPrice N M L (4*E) H η Y (CartesianEnergy.bottom d) (CartesianEnergy.top d)
  have hH : 0 ≤ H := mul_nonneg (by norm_num) i.k_pos.le
  have hη : 0 < η := collarFloor_pos i (half_pos hΔ)
  have hP : 0 < (2*Real.pi)^2 := by positivity
  obtain ⟨a,ha,ha₁,margin⟩ := four_entry_collar_margins (fun _ => K₀) (fun _ => G)
    (fun _ => Δ/2) (fun _ => half_pos hΔ)
  refine ⟨E₀,K',?_⟩
  filter_upwards [pos,narrow_incoming i hΔ hd,EntryData.shrinking_geometry Δ hd,
    center_profile_family t Ξ d hr₀,
    Ioo_mem_nhdsGT ha,packed_last (X := State) (CartesianEnergy.bottom d) (CartesianEnergy.top d) (Cartesian.spatial 2)
      Cartesian.e none some (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      E₀ Δ _ B₀ K' hΔ hP (hV.trans hB) i] with ε build narrow geo profiles he last
  obtain ⟨hw,cut,hcut,allPositive⟩ := build
  obtain ⟨_,restrict⟩ := narrow
  obtain ⟨small,stay⟩ := margin ε he.1 he.2.le i
  have he₁ := he.2.le.trans ha₁
  refine ⟨hw,cut,hcut,?_⟩
  intro ψ mem htime hnormal hper B q T hT r₁ r₂ S k b m heq ready trace hΦ hu hdata raw region two initial start
  have hψ := mem.smooth
  have positive := allPositive ψ mem htime hnormal hper
  obtain ⟨sub,_,face,tr⟩ := restrict B q r₁ r₂ K₀ ready trace
  have width : Δ*ε^2 ≤ d := by
    have ht' := (sub (right_mem_Icc.mpr (restrictFace B hw).sides)).2 0
    rw [face.right,ready.right,CartesianEnergy.top_zero,CartesianEnergy.top_zero] at ht'
    exact ht'
  have fixed := fun x => invariant_derivative ψ x dt (hψ.differentiable (by simp) x) (htime x)
  have entry (u : ℝ) (h : u ∈ Ico 0 T) :
      k.EntryData (entryBox hw h.1) (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ G :=
    EntryData.of_ready hw h.1 face ht hb hy rfl rfl hψ fixed (hG ψ mem _ width) (raw u h).1
  have h₀ : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have ep₀ := entry 0 h₀
  obtain ⟨_,inc,width₀,area⟩ := geo ep₀
  have side : ∀ j, b.lo j < b.hi j :=
    Fin.cases (sub_pos.mp (hw.trans_le width₀)) b.period
  let f := state k.q ∘ k.F
  have near (s : ℝ) (hs : s ∈ Ico 0 T) (z : Cell b) :
      ∀ᶠ x in 𝓝 (event s z), ContDiffAt ℝ ∞ f x :=
    material_packed_near (profile_smooth (entry s hs).lapse hψ)
      ((entry s hs).chart s (right_mem_Icc.mpr hs.1) z z.property)
  have field (s : ℝ) (hs : s ∈ Ico 0 T) (z : Cell b) :
      0 < k.q.J (k.F (event s z)) ∧ ∀ᶠ x in 𝓝 (event s z), ContDiffAt ℝ ∞ f x :=
    ⟨((entry s hs).chart s (right_mem_Icc.mpr hs.1) z z.property).self_of_nhds.valid.positive,
      near s hs z⟩
  have hin (z : Cell b) : k.q.J (k.F (event 0 z)) ≤ 1 ∧
      |(jet [none] f (event 0 z)).2.1.1 + ε*i.k| ≤ K'*ε^2 := by
    have hz : z.val ∈ Icc (entryBox hw h₀.1).lo (entryBox hw h₀.1).hi := z.property
    rw [ep₀.cell] at hz
    refine ⟨(congrArg k.q.J (ep₀.entry_point z)).le.trans
      (ep₀.face.upper z hz),?_⟩
    have hjet : PressureRows.D dt (k.q.J ∘ k.F) (event 0 z) =
        (jet [none] f (event 0 z)).2.1.1 :=
      jet_linear (near 0 h₀ z).self_of_nhds TerminalTrace.spacingMap [none]
    rw [← hjet]
    exact ep₀.entry_rate he.1 he₁ z
  have radius : (Δ/2)*ε^2 ≤ Δ*ε^2 :=
    mul_le_mul_of_nonneg_right (half_le_self hΔ.le) (sq_nonneg _)
  have test (u : ℝ) (h : u ∈ Ico 0 T) : k.CenterTest (entryBox hw h.1) K ε M L := by
    apply (entry u h).centerTest htime he.1 he₁ heq hTest plan rfl hcut width hspeed
      ⟨profiles.1,profiles.2.1,profiles.2.2.1,profiles.2.2.2 ψ mem⟩
    intro z hz
    obtain ⟨_,dist',slope⟩ := hdata z (sub hz)
    exact ⟨dist'.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)),slope⟩
  have spatial (u : ℝ) (h : u ∈ Ico 0 T) :
      k.SpatialTest (entryBox hw h.1) ε ρ (V+1) :=
    ((entry u h).periodic hy hper hΦ hu).spatialTest hρ (by positivity)
      (CartesianEnergy.bottom_y (Δ*ε^2)) (CartesianEnergy.top_y (Δ*ε^2)) (raw u h).2.2
  have onPrefix (u : ℝ) (h : u ∈ Ico 0 T) :=
    positive B q u h.1 r₁ r₂ heq ready trace hΦ hu (fun z hz =>
      let data := hdata z hz
      ⟨data.1,data.2.1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)),data.2.2⟩)
      (raw u h).1 (test u h) (raw u h).2.1 (spatial u h) region two initial start
  have paid (u : ℝ) (h : u ∈ Ico 0 T) : ∀ s ∈ Icc 0 u,
      PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none f
        (pulledPositionJet k.q k.F) N ε E₀ s := by
    obtain ⟨_,collar,_⟩ := raw u h
    have ep := entry u h
    obtain ⟨point,_,_,clock,drift,_,energy⟩ := onPrefix u h
    have germ := ep.germs hnormal
    have regular := (ep.periodic hy hper hΦ hu).regular_of_profile hcut point germ
    have floor := ep.trace_collar he.1 he₁ small stay drift (half_pos hΔ) radius rfl tr
    exact regular.uncut_of_trial point germ clock inc (by change 23 ≤ N; omega)
      he₁ hH hη (ep.initial_cap he.1 he₁) (fun s hs => (energy s hs).1.le)
      (fun s hs z hz hn => floor s hs z hz (Or.inl hn))
      (fun s hs z hz hn => collar s hs z hz (Or.inl hn))
  -- The physical cut needs small state and tilt, not just a finite
  -- integral with a constant that may depend on the amplitude.
  have control (s : ℝ) (hs : s ∈ Ico 0 T) (z : Cell b) :
      k.q.J (k.F (event s z)) ≤ 1 ∧
      ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5 := by
    obtain ⟨point,_,_,_,drift,_,_⟩ := onPrefix s hs
    have e := entry s hs
    have endtime := right_mem_Icc.mpr hs.1
    refine ⟨(point s endtime z z.property).spacing,?_⟩
    have h := drift s endtime z z.property [] (by decide)
    rw [entry_event (s := s) e.time (e.zero z)] at h
    change ‖state k.q (k.F (event s z)) - state k.q (k.F (event 0 z))‖ ≤ ε^5 at h
    have same : k.F (event 0 z) = event B.start z := ep₀.entry_point z
    rw [same] at h
    exact h
  -- On the flat member keep the original rate constant. The upper
  -- bound for the size of the whole pencil is chosen from this number.
  have rates (J₀ : ℝ) (hJ : J₀ = K' ∨ (ψ = 0 ∧ J₀ = K₀)) (z : Cell b) :
      |(jet [none] (state q ∘ k.F) (event 0 z)).2.1.1 + ε*i.k| ≤ J₀*ε^2 := by
    rcases hJ with rfl | ⟨flat,hflat⟩
    · exact (hin z).2
    · rw [hflat]
      have ep : k.EntryData (entryBox hw h₀.1) (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ 0 :=
        { ep₀ with bound := fun _ => by simp [flat] }
      have hjet : PressureRows.D dt (k.q.J ∘ k.F) (event 0 z) =
          (jet [none] f (event 0 z)).2.1.1 :=
        jet_linear (near 0 h₀ z).self_of_nhds TerminalTrace.spacingMap [none]
      change |(jet [none] f (event 0 z)).2.1.1 + ε*i.k| ≤ K₀*ε^2
      rw [← hjet]
      simpa only [add_zero,one_mul,zero_mul] using ep.entry_rate he.1 he₁ z
  refine ⟨fun s hs => paid s hs s (right_mem_Icc.mpr hs.1),control,rates,
    ep₀.initial_cap_sharp,?_⟩
  intro hmax restart
  have outcome := last b.lo b.hi inc side width₀ area 0 T N f (pulledPositionJet k.q k.F) S
    hT (by omega) ep₀.initial_cap_sharp field hin initial (fun u h _ _ _ => paid u h)
    hmax (fun h j hj floor slices =>
      restart (by simpa only [zero_add] using h) j hj floor ⟨E₀,slices⟩ control)
  refine ⟨near,outcome.2.1,outcome.2.2,?_,?_⟩
  · intro s hs z
    obtain ⟨_,_,_,_,_,jets,_⟩ := onPrefix s hs
    rw [← wK]
    exact (jets s (right_mem_Icc.mpr hs.1) z z.property).center
  · intro s hs z
    exact (entry s hs).germs hnormal s (right_mem_Icc.mpr hs.1) z z.property

/-- Specialization of the uniform family theorem to one smooth clock. -/
theorem canonical_last_with_drift (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (hper : ∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j))
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (M L E Y : ℝ), 0 < E → 0 ≤ Y → StripNorm.UniformTest (symbols e) Top.form K M L →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ (B : Box) (q : Chart) (T : ℝ) (hT : 0 < T) (r₁ r₂ : ℝ) (S : Set ℝ),
      let k := canonicalCut q B t ψ cut N ν₀ ε
      let b := entryBox hr hT.le
      let m := cutMinimum b (q.J ∘ k.F)
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) →
      (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) →
      (∀ z ∈ Icc B.lo B.hi, let p := event B.start z
        SmallCoefficient.Low q p ε D ∧ dist (q.U p) MHD.rest ≤ r/2 ∧ ‖(state q p).2.1.2‖ ≤ 1/2) →
      (∀ u (hu : u ∈ Ico 0 T), let b' := entryBox hr hu.1
        b'.On (fun x => ∀ᶠ y in 𝓝 x, Smooth q (k.F y)) ∧
        k.CollarJets b' Y ∧ (k.EntryBend b' ε ∨ k.WallSigns b' ∨ k.ExteriorJets b' ε ρ (V+1))) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E → T ∈ upperBounds S →
      (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ m s) →
        k.RestartMass b ε T →
        (∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
          ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) →
        ∃ v ∈ S, T < v) →
      k.CanonicalLast b i ε T B₀ K := by
  obtain ⟨r,hr,n,hn,price⟩ := canonical_last_family i e t (.fixed ψ hψ) reg hΩ
    ht hb hy hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,window⟩ :=
    price N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY test
  obtain ⟨_,_,prices⟩ := window M L E Y hE hY test
  filter_upwards [prices] with ε result
  obtain ⟨hw,cut,profile,solve⟩ := result
  refine ⟨hw,cut,profile,?_⟩
  intro B q T hT r₁ r₂ S k b m heq ready trace hΦ hu hdata raw region two initial start
  exact (solve ψ (ClockProfiles.fixed_mem ψ hψ) htime hnormal hper B q T hT r₁ r₂ S
    heq ready trace hΦ hu hdata raw region two initial start).2.2.2.2

/-- Compatibility form for continuations that only need a finite mass. -/
theorem canonical_last (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hψ : ContDiff ℝ ∞ ψ)
    (htime : ∀ y (s : ℝ), ψ (y + s • dt) = ψ y)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y)
    (hper : ∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j))
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, V ≤ B₀ →
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (M L E Y : ℝ), 0 < E → 0 ≤ Y → StripNorm.UniformTest (symbols e) Top.form K M L →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ (B : Box) (q : Chart) (T : ℝ) (hT : 0 < T) (r₁ r₂ : ℝ) (S : Set ℝ),
      let k := canonicalCut q B t ψ cut N ν₀ ε
      let b := entryBox hr hT.le
      let m := cutMinimum b (q.J ∘ k.F)
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) →
      (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) →
      (∀ z ∈ Icc B.lo B.hi, let p := event B.start z
        SmallCoefficient.Low q p ε D ∧ dist (q.U p) MHD.rest ≤ r/2 ∧ ‖(state q p).2.1.2‖ ≤ 1/2) →
      (∀ u (hu : u ∈ Ico 0 T), let b' := entryBox hr hu.1
        b'.On (fun x => ∀ᶠ y in 𝓝 x, Smooth q (k.F y)) ∧
        k.CollarJets b' Y ∧ (k.EntryBend b' ε ∨ k.WallSigns b' ∨ k.ExteriorJets b' ε ρ (V+1))) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E → T ∈ upperBounds S →
      (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ m s) →
        k.RestartMass b ε T → ∃ v ∈ S, T < v) →
      k.CanonicalLast b i ε T B₀ K := by
  obtain ⟨r,hr,n,hn,price⟩ := canonical_last_with_drift i e t ψ reg hΩ hψ htime hnormal
    hper ht hb hy hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,window⟩ :=
    price N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY test
  filter_upwards [window M L E Y hE hY test] with ε result
  obtain ⟨hw,cut,profile,solve⟩ := result
  refine ⟨hw,cut,profile,?_⟩
  intro B q T hT r₁ r₂ S k b m heq ready trace hΦ hu hdata raw region two initial start hmax restart
  exact solve B q T hT r₁ r₂ S heq ready trace hΦ hu hdata raw region two initial start hmax
    (fun short j hj floor mass _ => restart short j hj floor mass)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_last
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_last_with_drift

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_last_family
