import MHDFourCusp.EntranceSpatialNormalActual
import MHDFourCusp.EntranceSpatialSidePaid
import MHDFourCusp.EntrancePureSpatialCurrent

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- All noncentral pure spatial fine work, with the actual
normal replacement and the two genuine transverse columns. -/
theorem entrance_pure_spatial_fine_on_compact_clock
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U) (hrK : ∀ z ∈ K, (symbols e).RegularAt z)
    (t : Point →L[ℝ] ℝ) (g : Point → ℝ) {Kclock : Set Point}
    (hKclock : IsCompact Kclock)
    (hgs : ∀ x ∈ Kclock, ContDiffAt ℝ ∞ g x)
    (hgn : ∀ x ∈ Kclock, g x ≠ 0) :
    ∃ Cn Dn : ℝ, ∃ C₀ Cs Cb : Axis → ℝ,
      0 ≤ Cn ∧ 0 ≤ Dn ∧ (∀ k, 0 ≤ C₀ k ∧ 0 ≤ Cs k ∧ 0 ≤ Cb k) ∧
      ∀ (q : Chart) (d₀ : Point)
        (x : Point) (α : Word) (m ε G A₀ B M L G₀ A₁ L₀ : ℝ),
      let F := affineClock t d₀ g
      let p := F x
      let z := state q ∘ F
      let zN := LowerMatrix.normalized ε ∘ z
      x ∈ Kclock → 0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      zN x ∈ K → StripNorm.UniformTest (symbols e) Top.form K M L → α.length = N → 1 ≤ power α →
      3 ≤ N →
      t dt = 1 → t db = 0 → (∀ j : Axis, t (dy j) = 0) →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧
        D db g y = 0 ∧ g y ≠ 0) →
      (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
      (∀ i : Index, i ∈ α → i ≠ none →
        DifferentiableAt ℝ (nativeAffineWord t d₀ g (α.erase i) (state q)) p) →
      (∀ᶠ y in 𝓝 x, q.Valid (F y)) → ContDiffAt ℝ ∞ z x →
      PressureWord.Smooth q p → Normal.Gap (Top.c q p) →
      |(g x)⁻¹| ≤ G → (∀ j, |entranceClockSlope t g j x| ≤ A₀) →
      ‖Recovery.solve ((symbols e).coeff (zN x))‖ ≤ B →
      (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
      (∀ γ : Word, γ.length ≤ N → 2*γ.length ≤ N+1 →
        m ^ low γ * ‖jet γ zN x‖ ≤ U) →
      0 ≤ L₀ → (∀ i : Index, i ∈ α → i ≠ none → |step i (q.J ∘ F) x| ≤ L₀ * Real.sqrt (q.J p)) →
      |g x| ≤ G₀ → 0 ≤ A₁ →
      (∀ y z, |A q p y z| ≤ A₁*(‖y‖*‖z‖)) →
      let H := entranceWordColumn q t d₀ g α p
      let V := ((c q p).Z H, Corrected.B (c q p) H)
      let S := pulledScaledSize q F ε N m x
      let O := operator q.e ∘ z
      let W := fun i : Index => jet (α.erase i) (gradient z) x
      let I := Finset.univ.erase (none : Index)
      let E := g x • fineTestMap (c q p) (-(∑ i ∈ I, α.count i • step i O x (spatialMask (W i))))
      let cN := (symbols e).coeff (zN x)
      let L₁ := fun i : Index => 6*A₁*(Real.sqrt (L*StripNorm.testedCost M L)*S *
        (G₀*(α.count i : ℝ)*‖fineTestMap cN‖*S))
      let L₂ := fun i : Index => 6*A₁*(Real.sqrt (L*StripNorm.testedCost M L)*S *
        (G₀*(α.count i : ℝ)*‖frozenFineCLM cN‖*S))
      m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
        ∑ i ∈ I.filter (fun i => i ∈ α),
          (m^(-(4/5 : ℝ)) * (L₁ i*Cn*max 1 (B*(1+G+A₀+Dn))) +
          ∑ k : Axis, L₂ i * (m^(-(1/2 : ℝ))*(L₀*C₀ k+Cb k)+Cs k)) := by
  obtain ⟨Cn,Dn,hCn,hDn,hnormal⟩ :=
    entrance_spatial_normal_fine_on_compact_clock e N U hK hU hrK t g hKclock hgs hgn
  choose C₀ Cs Cb hside using (fun k : Axis => entrance_spatial_side_fine_pair e k N U hK hU hrK)
  refine ⟨Cn,Dn,C₀,Cs,Cb,hCn,hDn,fun k => ⟨(hside k).1,(hside k).2.1,(hside k).2.2.1⟩,?_⟩
  intro q d₀ x α m ε G A₀ B M L G₀ A₁ L₀ F p z zN hx hm hmin hJ he he₁ heq hznK hTest hN hp
    hN₀ ht hb hy hg hInv hL hv hz hs gap hG hA₀ hB hr hLow hL₀ hJd hG₀ hA₁ hform H V S O W I E cN L₁ L₂
  let a := fun y (j : Axis) => t y * D (dy j) g y
  let P := entrancePressureOperator q t d₀ g
  let y := fun i j : Index => g x • (-(α.count i : ℝ) •
      fineTestMap (c q p) (step i P x (Pi.single j (pulledStateJet q F (j :: α.erase i) x))))
  let Z := fun X : TestBlock => 2*A q p V.1 X.1 + ∑ j, 2*A q p (V.2 j) (X.2 j)
  let I₀ := I.filter (fun i => i ∈ α)
  let r := m ^ (2*power α)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have ha (j : Axis) : ContDiffAt ℝ ∞ (fun y => a y j) x := by
    change ContDiffAt ℝ ∞ (fun y => t y * step (sideIndex j) g y) x
    exact t.contDiff.contDiffAt.mul (step_smooth (hgs x hx) (sideIndex j))
  have hE : E = ∑ i ∈ I, (y i normalIndex + ∑ k : Axis, y i (sideIndex k)) :=
    entrance_pure_spatial_fine_current q t d₀ g x α hs hz (hgs x hx) (hgn x hx) ha
  have hE' : E = ∑ i ∈ I₀, (y i normalIndex + ∑ k : Axis, y i (sideIndex k)) := by
    rw [hE]
    symm
    exact Finset.sum_filter_of_ne (fun i _ hne => by
      by_contra hn
      have hzero := List.count_eq_zero_of_not_mem hn
      exact hne (by simp [y,hzero]))
  have hZa (X Y : TestBlock) : Z (X+Y) = Z X+Z Y := by
    simp only [Z,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    ring
  have hZ0 : Z 0 = 0 := by simp [Z]
  have hZsum {ι : Type} [DecidableEq ι] (f : ι → TestBlock) (J : Finset ι) :
      Z (∑ i ∈ J, f i) = ∑ i ∈ J, Z (f i) := by
    induction J using Finset.induction_on with
    | empty => simp [hZ0]
    | @insert i J hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,hZa,ih]
  have hNBound (i : Index) (hi : i ∈ I₀) :
      r * |Z (y i normalIndex)| ≤ m^(-(4/5 : ℝ))*(L₁ i*Cn*max 1 (B*(1+G+A₀+Dn))) := by
    obtain ⟨hiI,hiα⟩ := Finset.mem_filter.mp hi
    have hino := (Finset.mem_erase.mp hiI).1
    have h := hnormal q d₀ x α i m ε G A₀ B M L G₀ A₁ hx hm hmin hJ he he₁ heq hznK hTest hN hp
      hiα hN₀ ht hb hy hg hInv (hL i hiα hino) hv hz hs gap hG hA₀ hB hr hLow hG₀ hA₁ hform
    change r * |Z (y i normalIndex)| ≤ _ at h
    exact h.trans_eq (by dsimp only [L₁]; ring)
  have hSBound (i : Index) (hi : i ∈ I₀) (k : Axis) :
      r * |Z (y i (sideIndex k))| ≤ L₂ i*(m^(-(1/2 : ℝ))*(L₀*C₀ k+Cb k)+Cs k) := by
    obtain ⟨hiI,hiα⟩ := Finset.mem_filter.mp hi
    have hino := (Finset.mem_erase.mp hiI).1
    obtain ⟨hd,h0,hdb,hn⟩ := hg.self_of_nhds
    have h := (hside k).2.2.2 q t d₀ g x α i m ε M L G₀ A₁ L₀ hm hmin hJ he he₁ heq hTest hznK
      hiα hN ht hv hInv hs hz (hgs x hx) ha hr hLow hL₀ (hJd i hiα hino) hG₀ hA₁ hform
    exact h
  change r * |Z E| ≤ _
  rw [hE',hZsum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr₀).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [hZa,hZsum]
  have hlocal : |Z (y i normalIndex) + ∑ k : Axis, Z (y i (sideIndex k))| ≤
      |Z (y i normalIndex)| + ∑ k : Axis, |Z (y i (sideIndex k))| :=
    (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
  calc
    _ ≤ r*(|Z (y i normalIndex)| + ∑ k : Axis, |Z (y i (sideIndex k))|) :=
      mul_le_mul_of_nonneg_left hlocal hr₀
    _ = r*|Z (y i normalIndex)| + ∑ k : Axis, r*|Z (y i (sideIndex k))| := by
      rw [mul_add,Finset.mul_sum]
    _ ≤ _ := add_le_add (hNBound i hi) (Finset.sum_le_sum fun k _ => hSBound i hi k)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_pure_spatial_fine_on_compact_clock
