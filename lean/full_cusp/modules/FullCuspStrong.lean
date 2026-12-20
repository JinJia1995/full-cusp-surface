import TerminalNative3
import FullCuspUniform

/-!
# A common reference chart and the smooth approximations

The normalization functional is prescribed before choosing the branch.
For the augmented equation it can therefore ignore the passive block.
The smooth family, the regular exterior and the convergence of first
derivatives belong to the same solution as the terminal atlas.
-/

namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm MeasureTheory Frame
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}

/-- All the choices in this record precede the periods and the data. -/
structure GraphSetup (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (Ω : Set E) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ) (ℓ : E →L[ℝ] ℝ) where
  b : Normal.Symbols (Fin n) E
  dir : b.D = D
  label : b.ℓ = ℓ
  S : Q (Fin n) E → LocalEnergy.Form E
  K : Set (Q (Fin n) E)
  ref : Reference b f w x₀ K
  win : ShapeWindow ref
  wave : Datum b A f w x₀
  M : ℝ
  H : ℝ
  test : UniformTest b S K M H
  compact : IsCompact K
  safe : Prod.fst '' K ⊆ Ω

/-- The approximation retains the exact constants of the closed-graph
and exterior estimates, as well as the classical limit of the whole field. -/
structure GraphApproximation (g : GraphSetup A D Ω f w x₀ ℓ)
    {period : Fin n → ℝ} (hp : ∀ i, 0 < period i)
    (N : ℕ) (τ ξ ρ d Dext : ℝ) (outer : Set E) (T : ℝ) (V : Space n → E) where
  k : ℕ
  L : ℝ
  aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L
  H : Set E
  compact : IsCompact H
  safe : H ⊆ Ω
  Tᵢ : ℕ → ℝ
  Uᵢ : ℕ → Space n → E
  Wᵢ : ℕ → Space n → E
  fᵢ : ℕ → Space n → E
  Yᵢ : ℕ → Space n → E
  hs : 0 < Plane.T w x₀-τ
  ht : ∀ i, Plane.T w x₀-τ < Tᵢ i
  lim : Tendsto Tᵢ atTop (𝓝 T)
  hts : Plane.T w x₀-τ < T
  htb : T ≤ Plane.T w x₀+τ
  main : ∀ i, SmoothResult (axes g.ref.width period hp) g.win g.S A N (Wᵢ i) τ (Tᵢ i) ξ ρ
  app : PastApproximation (axes g.ref.width period hp) aux (cylinderVolume g.ref.width period hp)
    (f ∘ Cartesian.longitudinal n) H g.ref.c Tᵢ fᵢ
    (fun i => Reg.full (time n) (Plane.T w x₀-τ) (Uᵢ i) (Wᵢ i))
  sol : ClassicalLimit (axes g.ref.width period hp) aux (cylinderVolume g.ref.width period hp)
    (limitField fᵢ) (fun i => Reg.full (time n) (Plane.T w x₀-τ) (Uᵢ i) (Wᵢ i)) T V
  jets : ∀ x, time n x ∈ Ioo 0 T →
    LocalJets (fun i => Reg.full (time n) (Plane.T w x₀-τ) (Uᵢ i) (Wᵢ i)) x
  hd : 0 < d
  sep : ∀ v ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
    g.ref.track v (-(g.ref.r/4)) ≤ g.ref.track (Plane.T w x₀) 0-3*d ∧
    g.ref.track (Plane.T w x₀) 0+3*d ≤ g.ref.track v (g.ref.r/4)
  hn : 0 ≤ ξ
  htol : ξ ≤ g.win.tol
  close : ξ*(g.ref.c/100) ≤ d/2
  hy : ∀ i, ContDiff ℝ ∞ (Yᵢ i)
  hper : ∀ i j, Function.Periodic (Yᵢ i) ((axes g.ref.width period hp).period j)
  hslab : ∀ i v, v ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ) →
    SliceBound (axes g.ref.width period hp) (cylinderVolume g.ref.width period hp)
      (f ∘ Cartesian.longitudinal n) outer (Yᵢ i) v Dext
  hfar : ∀ i x, time n x ∈ Ico (Plane.T w x₀-τ) (Tᵢ i) →
    2*d < |Cartesian.longitudinal n x-g.ref.track (Plane.T w x₀) 0| → Wᵢ i =ᶠ[𝓝 x] Yᵢ i

variable [FiniteDimensional ℝ E]

/-- The atlas is obtained from the very sequence kept above. -/
theorem GraphApproximation.atlas {g : GraphSetup A D Ω f w x₀ ℓ}
    {period : Fin n → ℝ} {hp : ∀ i, 0 < period i}
    {N : ℕ} {τ ξ ρ d Dext T : ℝ} {outer : Set E} {V : Space n → E}
    (G : GraphApproximation g hp N τ ξ ρ d Dext outer T V)
    (prof : Profile A f w x₀ Ω) (near : |T-Plane.T w x₀| ≤ ξ/100) :
    TerminalCuspAtlas g.ref.width period hp V T := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact terminal_cusp_atlas_from_approximation g.ref.width hp g.wave prof g.test g.compact
    G.hs G.ht G.lim G.hts G.htb G.hn G.htol near G.main G.sol G.jets
    G.hd G.sep G.close G.hy G.hper G.hslab G.hfar

/- Fix the scale of the characteristic vector using a specified functional. -/
set_option maxHeartbeats 1200000 in
theorem Symmetric.branch_label (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ b : Normal.Symbols (Fin n) E, b.D = D ∧ b.ℓ = ℓ ∧ SimpleWave.Datum b A f w x₀ ∧
      (∀ p, b.M p = pencil A D p - b.Λ p • ContinuousLinearMap.id ℝ E) ∧
      ∀ᶠ p in 𝓝 (f x₀,(0 : Fin n → ℝ)), ContDiffAt ℝ ∞ b.R p ∧ ContDiffAt ℝ ∞ b.Λ p ∧
        b.ℓ (b.R p) = 1 ∧ LinearMap.ker (b.M p).toLinearMap =
          Submodule.span ℝ ({b.R p} : Set E) := by
  obtain ⟨g,center,near,sel⟩ := sys.solve prof ℓ unit
  let b := symbols A D ℓ g
  have base : b.R (f x₀,0) = deriv f x₀ := congrArg Prod.fst center
  have diff : DifferentiableAt ℝ b.Λ (f x₀,0) :=
    near.self_of_nhds.1.snd.differentiableAt (by simp)
  refine ⟨b,rfl,rfl,datum_plane b A f w x₀ prof.smooth prof.speed prof.wave prof.compression
    unit base diff ?_ sel,fun _ => rfl,?_⟩
  · filter_upwards [near] with p hp
    intro flat
    refine ⟨hp.2.1,fun v hv => ?_⟩
    have mem : v ∈ LinearMap.ker (b.M p).toLinearMap := by
      change (pencil A D p) v - (g p).2 • v = 0
      change A p.1 v = (g p).2 • v at hv
      simp [pencil,flat,hv]
    rw [show LinearMap.ker (b.M p).toLinearMap = Submodule.span ℝ ({b.R p} : Set E)
      from hp.2.2] at mem
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    exact ⟨r,hr.symm⟩
  filter_upwards [near] with p hp
  exact ⟨hp.1.fst,hp.1.snd,hp.2⟩


set_option maxHeartbeats 26000000 in
/-- A common chart, restart parameters and compact state set for every
permitted support and perturbation, with the exterior bound fixed before
the individual datum. -/
theorem Symmetric.strong_order_graphs (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hd : 2 ≤ n+1) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ (g : GraphSetup A D Ω f w x₀ ℓ), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localExistence g.ref.width period hp A D Ω f →
    ∃ (d σ : ℝ) (outer X : Set E), 0 < d ∧ IsCompact outer ∧ outer ⊆ Ω ∧
    IsCompact X ∧ X ⊆ Ω ∧ 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (H : Set E) (ρ Dext : ℝ), IsCompact H ∧ H ⊆ X ∧ 0 < ρ ∧ ρ ≤ g.ref.c/50 ∧
    ∃ η C ε m M J₀ Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < J₀ ∧ 0 < Lp ∧
    ∀ Z : List (Fin (n+1)) → Point n → E, WeakPerturbation N period P D₀ Z →
    let size := Real.sqrt (∑ α ∈ words (Fin (n+1)) (N+1),
      ∫ x in supportCell period P D₀, ‖Z α x‖^2)
    size ≤ η →
    ∃ (T : ℝ) (U : Space n → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ᵐ z ∂volume, U (spatial n z) = f (z 0) + Z [] z) ∧
      (∀ x, time n x = 0 → D₀ ≤ |Cartesian.longitudinal n x-P| →
        U x = f (Cartesian.longitudinal n x)) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ H) ∧
      (∀ x, time n x ∈ Ico 0 T → ContinuousWithinAt U {y | 0 ≤ time n y} x) ∧
      (∀ x, time n x ∈ Ioo 0 T → ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      ContDiffOn ℝ 1 U {x | time n x ∈ Ico 0 T} ∧ RightRegular A D T U ∧
      ClassicalLifespan period A D Ω T U ∧ TerminalCusp g.ref.width period hp U s T ε m M J₀ Lp ∧
      StrongApproximation g.ref.width period hp A D f N P D₀ T U ∧ TerminalCuspAtlas g.ref.width period hp U T ∧
      Nonempty (GraphApproximation g hp N τ (100*(C*size)) ρ d Dext outer T U) := by
  obtain ⟨b,dir,label,datum,matrix,near⟩ := sys.branch_label prof ℓ unit
  obtain ⟨K,W,⟨problem⟩⟩ := sys.problem prof hd b dir datum matrix near
  subst D
  obtain ⟨Mtest,Htest,test⟩ := uniform_test problem.p (fun z hz =>
    (problem.hs z hz).continuousAt.continuousWithinAt) problem.pos problem.symm
  obtain ⟨ref,win,run⟩ :=
    StripNorm.prefix_cusp_uniform_exterior (e := @e n) (t := none) (a := some 0)
      (y := fun i : Fin n => some i.succ) (θ := time n) (l := Cartesian.longitudinal n)
      problem.wave problem.tail problem.stationary problem.laws problem.hs problem.pos
      problem.symm (contDiff_norm_sq ℝ) problem.hd problem.p problem.hv problem.hadj
      problem.room Ω problem.ho problem.proj problem.inside problem.B₀ problem.hB₀
      problem.pos₀ problem.sym₀ problem.hA problem.hD problem.adjA problem.adjD
  let g : GraphSetup A b.D Ω f w x₀ ℓ :=
    ⟨b,rfl,label,_,K,ref,win,problem.wave,Mtest,Htest,test,problem.p.compact,problem.proj⟩
  refine ⟨g,?_⟩
  intro period hp lc
  obtain ⟨d,σ,outer,X,hd',ho,hsafe,hX,hsub,hσ,hs,short⟩ := run (axes ref.width period hp) (axes_inj ref.width period hp)
    (axes_span ref.width period hp) (cylinderVolume ref.width period hp)
    (lc.compact_theory (p := b) sys)
    (fun sub law => prefix_convergence ref.width hp (p := b) sys prof sub law)
  refine ⟨d,σ,outer,X,hd',ho,hsafe,hX,hsub,hσ,hs.trans_lt ref.time,?_⟩
  intro τ hτ small T₀ s
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨max N₀ (2*Weights.sob (n+1)+2),?_⟩
  intro N hN P D₀
  obtain ⟨old,room⟩ := max_le_iff.mp hN
  obtain ⟨k,L,pre,aux,H,compact,hHX,left,right,width,geo,geo₂,ρ,δ,ξ₀,ε,m,M,J₀,Lp,Dext,
    hρ,hρc,hδ,hξ,hε,hm,hM,hJ,hL,solve⟩ := choose N old P D₀
  have safe := hHX.trans hsub
  obtain ⟨η,C,hη,hC,radius⟩ := data_radius hδ hξ
  refine ⟨H,ρ,Dext,compact,hHX,hρ,hρc,
    η,C,ε/2,m,M,J₀,Lp,hη,hC,half_pos hε,hm,hM,hJ,hL,?_⟩
  intro Z data size bound
  let J := data.rows pre.lo pre.up f prof.smooth
  obtain ⟨ξ,hn,hx,mass,err⟩ := radius _ bound
  have jets := data.supported ref.width hp pre.lo pre.up f prof.smooth
  have trace := data.trace pre.lo pre.up f prof.smooth
  have periods (j : Fin n) : pre.up j.succ - pre.lo j.succ = period j := by
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width j.succ (Fin.succ_ne_zero _)
  have energy := (data.cylinder_mass hp pre.lo pre.up periods left right f prof.smooth).le.trans mass
  obtain ⟨T,U,life,_,error,cell,stay,sol,exterior,path,dev,cont,family,_⟩ :=
    solve ξ hn hx J jets energy
  have late := (lt_add_of_pos_right s (half_pos hτ)).trans_le life.1
  have onCell : ∀ᵐ z ∂Cell.cellVolume pre.lo pre.up,
      U (spatial n z.val) = f (z.val 0) + Z [] z.val := by
    simpa only [Reg.liftCell,Axes.origin,zero_smul,zero_add] using cell.1.symm.trans trace
  have per (i : Fin n) : Function.Periodic U (period i • e (some i.succ)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,limit,_⟩ := dev
    rw [← axes_period ref.width period hp]
    exact limit.per i
  have flow : ClassicalFlow period A b.D Ω T U := by
    intro q hq
    exact ⟨H,compact,safe,development_slab ref.width hp prof ref.positive dev
      per stay cont sol q hq.1 hq.2⟩
  have regular := development_right ref.width hp (p := b) sys prof compact safe
    ref.positive geo₂ stay dev
  have hs₀ : 0 < s := sub_pos.mpr (small.trans_lt (hs.trans_lt ref.time))
  have strong := (strong_development (p := b) sys prof geo₂ compact safe ref.positive
    room periods left right dev).2
  obtain ⟨Tᵢ,Uᵢ,Wᵢ,fᵢ,hlim,main,app,limit,hpos,hTᵢ,jets',
    Yext,_,hsep,htol,hcut,hy,hper,hslab,hfar⟩ := family
  let G : GraphApproximation g hp N τ ξ ρ d Dext outer T U :=
    ⟨k,L,aux,H,compact,safe,Tᵢ,Uᵢ,Wᵢ,fᵢ,Yext,hpos,hTᵢ,hlim,late,life.2.le,
      main,app,limit,jets',hd',hsep,hn,htol,hcut,hy,hper,hslab,hfar⟩
  refine ⟨T,U,life,error.trans_eq err,per,?_,exterior,stay,cont,sol,regular.contDiff,regular,
    flow.lifespan sys hs₀ late path,terminal_cusp path late (half_pos hε) hm,strong,
    G.atlas prof error,?_⟩
  · exact data.cylinder_trace hp pre.lo pre.up periods left right f U per exterior onCell
  · have identify : 100*(C*size) = ξ := by rw [← err]; ring
    rw [identify]
    exact ⟨G⟩

section Three
variable {D : Fin 2 → E → E →L[ℝ] E}

set_option maxHeartbeats 6800000 in
theorem Symmetric.strong_order_native3_fixed (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ (g : GraphSetup A D Ω f w x₀ ℓ), ∀ (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i),
    ∃ (d σ : ℝ) (outer X : Set E), 0 < d ∧ IsCompact outer ∧ outer ⊆ Ω ∧
    IsCompact X ∧ X ⊆ Ω ∧ 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (H : Set E) (ρ Dext : ℝ), IsCompact H ∧ H ⊆ X ∧ 0 < ρ ∧ ρ ≤ g.ref.c/50 ∧
    ∃ η C ε m M J₀ Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < J₀ ∧ 0 < Lp ∧
    ∀ Z : List (Fin (2+1)) → Point 2 → E, WeakPerturbation N period P D₀ Z →
    let size := Real.sqrt (∑ α ∈ words (Fin (2+1)) (N+1),
      ∫ x in supportCell period P D₀, ‖Z α x‖^2)
    size ≤ η →
    ∃ (T : ℝ) (U : Space 2 → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ᵐ z ∂volume, U (spatial 2 z) = f (z 0) + Z [] z) ∧
      (∀ x, time 2 x = 0 → D₀ ≤ |Cartesian.longitudinal 2 x-P| →
        U x = f (Cartesian.longitudinal 2 x)) ∧
      (∀ x, time 2 x ∈ Ico 0 T → U x ∈ H) ∧
      (∀ x, time 2 x ∈ Ico 0 T → ContinuousWithinAt U {y | 0 ≤ time 2 y} x) ∧
      (∀ x, time 2 x ∈ Ioo 0 T → ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      ContDiffOn ℝ 1 U {x | time 2 x ∈ Ico 0 T} ∧ RightRegular A D T U ∧
      ClassicalLifespan period A D Ω T U ∧ TerminalCusp g.ref.width period hp U s T ε m M J₀ Lp ∧
      StrongApproximation g.ref.width period hp A D f N P D₀ T U ∧ TerminalCuspAtlas g.ref.width period hp U T ∧
      Nonempty (GraphApproximation g hp N τ (100*(C*size)) ρ d Dext outer T U) := by
  obtain ⟨g,run⟩ := sys.strong_order_graphs prof (by decide) ℓ unit
  exact ⟨g,fun period hp => run period hp
    (sys.native_localExistence3 prof g.ref.width period hp)⟩

set_option maxHeartbeats 6800000 in
/-- The three-dimensional theorem, with no local-existence hypothesis,
keeping the common amplitude chart and its actual approximation. -/
theorem Symmetric.strong_order_native3_graphs (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ (g : GraphSetup A D Ω f w x₀ ℓ), ∀ (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i),
    ∃ (d σ : ℝ) (outer : Set E), 0 < d ∧ IsCompact outer ∧ outer ⊆ Ω ∧
    0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (H : Set E) (ρ Dext : ℝ), IsCompact H ∧ H ⊆ Ω ∧ 0 < ρ ∧ ρ ≤ g.ref.c/50 ∧
    ∃ η C ε m M J₀ Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < J₀ ∧ 0 < Lp ∧
    ∀ Z : List (Fin (2+1)) → Point 2 → E, WeakPerturbation N period P D₀ Z →
    let size := Real.sqrt (∑ α ∈ words (Fin (2+1)) (N+1),
      ∫ x in supportCell period P D₀, ‖Z α x‖^2)
    size ≤ η →
    ∃ (T : ℝ) (U : Space 2 → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ᵐ z ∂volume, U (spatial 2 z) = f (z 0) + Z [] z) ∧
      (∀ x, time 2 x = 0 → D₀ ≤ |Cartesian.longitudinal 2 x-P| →
        U x = f (Cartesian.longitudinal 2 x)) ∧
      (∀ x, time 2 x ∈ Ico 0 T → U x ∈ H) ∧
      (∀ x, time 2 x ∈ Ico 0 T → ContinuousWithinAt U {y | 0 ≤ time 2 y} x) ∧
      (∀ x, time 2 x ∈ Ioo 0 T → ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      ContDiffOn ℝ 1 U {x | time 2 x ∈ Ico 0 T} ∧ RightRegular A D T U ∧
      ClassicalLifespan period A D Ω T U ∧ TerminalCusp g.ref.width period hp U s T ε m M J₀ Lp ∧
      StrongApproximation g.ref.width period hp A D f N P D₀ T U ∧ TerminalCuspAtlas g.ref.width period hp U T ∧
      Nonempty (GraphApproximation g hp N τ (100*(C*size)) ρ d Dext outer T U) := by
  obtain ⟨g,run⟩ := sys.strong_order_native3_fixed prof ℓ unit
  refine ⟨g,?_⟩
  intro period hp
  obtain ⟨d,σ,outer,X,hd,ho,safe,_,sub,hσ,hT,choose⟩ := run period hp
  refine ⟨d,σ,outer,hd,ho,safe,hσ,hT,?_⟩
  intro τ hτ small T₀ s
  obtain ⟨N₀,order⟩ := choose τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨H,ρ,Dext,compact,hHX,solve⟩ := order N hN P D₀
  exact ⟨H,ρ,Dext,compact,hHX.trans sub,solve⟩

end Three

end
end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.branch_label
#print axioms Cusp.Branch.GraphApproximation.atlas
#print axioms Cusp.Branch.Symmetric.strong_order_native3_fixed
#print axioms Cusp.Branch.Symmetric.strong_order_native3_graphs
