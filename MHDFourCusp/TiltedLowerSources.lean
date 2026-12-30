import MHDFourCusp.TiltedLowerBalance
import MHDFourCusp.TiltedCurlReduce
import MHDFourCusp.PressureCommutator
import ActualRows

/-! Resolve the column work in the lower balance into the five
native rows and the two explicit curl corrections. The three
compatibility identities in Column.Raw are not hypotheses here. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy (Graph Col Errors partialD totalDiv)
open Column (Dir Coeff)
open Column.Dir
open Recovery.Product (normalCurl transverseCurlY clock_red1_with_curl clock_red2_with_curl
  clock_Z_curl_contraction)

abbrev lowerNativeRows (c : Coeff (Fin 2) State) (X : Dir (Fin 2) → Col) : Errors :=
  StripNorm.rowError c X

def lowerCurlRows (c : Coeff (Fin 2) State) (X : Dir (Fin 2) → Col) : Errors :=
  let e := lowerNativeRows c X
  ⟨⟨e.j,e.k,e.v,fun i => e.w i + ∑ j, c.C j (transverseCurlY c X i j)⟩,
    fun i => e.compat i - normalCurl X i • c.V⟩

private theorem lower_curl_ehat (c : Coeff (Fin 2) State) (X : Dir (Fin 2) → Col)
    (i : Fin 2) :
    c.ehat (lowerCurlRows c X) i =
      c.ehat (lowerNativeRows c X) i + ∑ j, c.C j (transverseCurlY c X i j) := by
  simp only [lowerCurlRows,Coeff.ehat]
  abel

/-- The curl correction in the Z source is exactly in the M part and
the J part already present in the lower energy. -/
theorem lower_frozen_Z_from_actual_rows (c : Coeff (Fin 2) State) (X : Dir (Fin 2) → Col)
    (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    let e := lowerCurlRows c X
    c.JL (fun j => c.Z (X j)) =
      c.M (e.v + ∑ i, c.C i (e.compat i)) + c.J • (∑ i, c.C i (c.ehat e i)) := by
  intro e
  let r := lowerNativeRows c X
  have h₁ := clock_red1_with_curl c X r rfl (fun _ => rfl)
  have h₂ (i : Fin 2) := clock_red2_with_curl c X r i rfl rfl
  have h := clock_Z_curl_contraction c X r hR hRi h₁ h₂
  rw [h]
  have he (i : Fin 2) : c.ehat (lowerCurlRows c X) i =
      c.ehat r i + ∑ j, c.C j (transverseCurlY c X i j) := lower_curl_ehat c X i
  change _ = c.M (r.v + ∑ i, c.C i (r.compat i - normalCurl X i • c.V)) +
    c.J • (∑ i, c.C i (c.ehat (lowerCurlRows c X) i))
  simp_rw [he]
  simp only [map_add,map_sub,map_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_add]
  abel

variable {G : Graph} {W : Point → Col} {p : Point}

theorem lower_actual_Z_source (h : G.Smooth W p)
    (hR : (G.q p).M (G.q p).R = 0)
    (hRi : ∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) :
    let e := lowerCurlRows (G.c p) (Graph.diff W p)
    G.fields.JL (G.Z W) p =
      (G.c p).M ((G.c p).Q e (W p) (G.change p)) +
      (G.c p).J • (G.c p).Q₀ e (W p) (G.change p) := by
  intro e
  let c := G.c p
  let X := Graph.diff W p
  let δ := G.change p
  rw [Graph.Smooth.JL]
  simp only [h.Z_deriv, Coeff.dZ_restore]
  change c.JL (fun j => c.Z (X j) + c.T (W p) (δ j)) = _
  rw [c.JL_add (fun j => c.Z (X j)) (fun j => c.T (W p) (δ j)),
    lower_frozen_Z_from_actual_rows c X hR hRi]
  unfold Coeff.JL Coeff.along Coeff.Q Coeff.Q₀
  simp only [map_add,smul_add,map_sum]
  abel

def lowerActualYForce (G : Graph) (W : Point → Col) (p : Point) (i : Fin 2) : State :=
  let c := G.c p
  let X := Graph.diff W p
  let δ := G.change p
  show State from -c.Z (X (y i)) - c.s (X (y i)) • c.R +
    c.ehat (lowerCurlRows c X) i - (W p).k i • c.D₀ (fun j => (δ j).V)

/-- The unprojected Y force retains the true curl without a compatibility
hypothesis. This version does not require a gauge either. -/
theorem lower_actual_Y_source (h : G.Smooth W p) (i : Fin 2) :
    TransportFlux.material (G.c p) (G.curve W p) i = lowerActualYForce G W p i := by
  let c := G.c p
  let X := Graph.diff W p
  let δ := G.change p
  have h₂ := clock_red2_with_curl c X (lowerNativeRows c X) i rfl rfl
  have he := lower_curl_ehat c X i
  have hEq : c.D₀ (fun j => c.Y (X j) i) =
      show State from -c.Z (X (y i)) - c.s (X (y i)) • c.R + c.ehat (lowerCurlRows c X) i := by
    rw [he]
    exact (eq_sub_of_add_eq (eq_sub_of_add_eq h₂)).trans (by abel)
  unfold TransportFlux.material lowerActualYForce
  simp only [fun j => ((h.realizes j).derivY i).deriv, Coeff.dY_restore]
  change c.D₀ (fun j => c.Y (X j) i - (W p).k i • (δ j).V) = _
  rw [c.D₀_sub (fun j => c.Y (X j) i) (fun j => (W p).k i • (δ j).V),
    c.D₀_mul ((W p).k i) (fun j => (δ j).V), hEq]

theorem lower_remaining_from_actual_rows (h : G.Smooth W p)
    (hR : (G.q p).M (G.q p).R = 0)
    (hRi : ∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) :
    lowerRemaining G W p =
      G.sourceZ W p (lowerCurlRows (G.c p) (Graph.diff W p)) +
        TransportFlux.paired (G.c p) (W p) (G.fields.A p) (lowerActualYForce G W p) +
        G.fields.cross (G.Z W) p + G.errorY W p + G.lowerRegularCoefficient W p := by
  unfold lowerRemaining
  rw [lower_actual_Z_source h hR hRi,
    show TransportFlux.material (G.c p) (G.curve W p) = lowerActualYForce G W p
      from funext (lower_actual_Y_source h)]
  unfold Graph.sourceZ
  have hM : (G.c p).M = G.fields.M p := rfl
  have hJ : (G.c p).J = G.fields.J p := rfl
  rw [hM,hJ]
  simp only [map_add,map_smul,smul_eq_mul]
  ring


/-- The projected expression is recovered from the fixed pressure
gauge; no mixed-derivative condition is used. -/
theorem lower_actual_Y_force_projected
    (hV : (G.c p).ℓ (G.c p).V = 0)
    (hw : ∀ i j, (G.c p).ℓ ((Graph.diff W p (.y i)).w j) = 0)
    (i : Fin 2) :
    lowerActualYForce G W p i =
      -(G.c p).P ((G.c p).Z (Graph.diff W p (.y i))) +
      (G.c p).ehat (lowerCurlRows (G.c p) (Graph.diff W p)) i -
      (W p).k i • (G.c p).D₀ (fun j => (G.change p j).V) := by
  dsimp only [lowerActualYForce]
  rw [(G.c p).s_eq _ hV (hw i)]
  simp only [Coeff.P,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,neg_smul]
  abel

open PressureRows (Chart Axis D db dy clockChange)
open Divergence (dt)
open scoped ContDiff Topology

/-- The fixed pressure gauge survives differentiation of the native
representative of the pulled word. It does not set any curl to zero. -/
theorem entrance_lower_word_transverse_gauge
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (j : Axis) (ht : t dt = 1)
    (hI : g (clockChange t dt g x) = g x) (hn : g x ≠ 0)
    (hg' : ContinuousAt g (clockChange t dt g x))
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y) :
    ∀ᶠ z in 𝓝 (affineClock t d₀ g x),
      q.e.ℓ ((entranceWordColumn q t d₀ g α z).w j) = 0 := by
  let F := affineClock t d₀ g
  let p := F x
  let K := fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀)
  let L := q.e.ℓ.comp (transverseState j)
  have he : K p = x := by
    dsimp only [K,p,F,affineClock]
    rw [add_sub_cancel_right]
    exact PressureRows.clock_inverse_at t dt g x ht hn hI
  have hgInv := hg'.inv₀ (show g (clockChange t dt g x) ≠ 0 by rwa [hI])
  have hK₀ : ContinuousAt (fun z => clockChange t dt (fun u => (g u)⁻¹) z)
      (clockChange t dt g x) := by
    unfold clockChange
    fun_prop
  have hF₀ : p-d₀ = clockChange t dt g x := by
    dsimp only [p,F,affineClock]
    rw [add_sub_cancel_right]
  have hK₁ : ContinuousAt (fun z => clockChange t dt (fun u => (g u)⁻¹) z) (p-d₀) := by
    rw [hF₀]
    exact hK₀
  have hK : Tendsto K (𝓝 p) (𝓝 x) := by
    rw [← he]
    exact (hK₁.comp (f := fun z : Point => z - d₀) (x := p) (continuousAt_id.sub continuousAt_const)).tendsto
  have hlabel : PressureRows.label (dy j) = 0 := by
    change Cartesian.e (some j.succ) (some 0) = 0
    simp [Cartesian.e]
  have hgerm : (fun y => L (state q (F y))) =ᶠ[𝓝 x] fun _ => 0 :=
    hv.mono fun y h => (h.gauge (dy j)).self_of_nhds.trans hlabel
  have hz : ∀ᶠ y in 𝓝 x, L (jet α (state q ∘ F) y) = 0 := by
    filter_upwards [hs,jet_congr hgerm α] with y hy hζ
    exact (jet_linear hy L α).symm.trans (hζ.trans (jet_zero α))
  exact hK.eventually hz

theorem entrance_lower_diff_gauge
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (ht : t dt = 1)
    (hI : g (clockChange t dt g x) = g x) (hn : g x ≠ 0)
    (hg' : ContinuousAt g (clockChange t dt g x))
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y)
    (hW : Graph.ColumnC1 (entranceWordColumn q t d₀ g α) (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    ∀ i j : Axis, (G.c p).ℓ ((Graph.diff W p (.y i)).w j) = 0 := by
  intro p G W i j
  have hd := (hW.w j).differentiableAt (by simp)
  have hh := (PressureRows.HasD.eval hd (dy i)).linear q.e.ℓ
  have hz := entrance_lower_word_transverse_gauge q t d₀ g x α j ht hI hn hg' hv hs
  change q.e.ℓ (partialD (.y i) (fun z => (W z).w j) p) = 0
  rw [PressureEnergy.partial_eq hd]
  exact hh.fixed 0 hz

/-- The signed balance with both dissipative terms and the actual
curl-corrected sources on the entrance word. -/
theorem entrance_lower_signed_from_actual_rows
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ ∞ g x) (hg' : ContDiffAt ℝ ∞ g (clockChange t dt g x))
    (hI : g (clockChange t dt g x) = g x) (hn : g x ≠ 0)
    (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : Smooth q (affineClock t d₀ g x))
    (hcut : ContDiffAt ℝ 1 cut ((affineClock t d₀ g x) (some 0))) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    let a := fun i : Axis => t x * D (dy i) g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let e := lowerCurlRows (G.c p) (Graph.diff W p)
    totalDiv (affineLowerCurrent G W t d₀ g) x +
      g x * (G.fields.m' p * G.squareM W p) - D dt J x * lowerTiltedMass G W p a =
      g x * (G.fields.σ p * D db J x * lowerSpacingMass G W p +
        ∑ i, D (dy i) J x * lowerSpacingSide G W p i) +
      g x * (G.sourceZ W p e +
        TransportFlux.paired (G.c p) (W p) (G.fields.A p) (lowerActualYForce G W p) +
        G.fields.cross (G.Z W) p + G.errorY W p + G.lowerRegularCoefficient W p) := by
  intro F p J a G W e
  have hG : G.FrameC1 p :=
    (PressureEnergy.Solution.frame_C1 h.valid (cut := cut) hcut
      (h.speed.of_le (by decide)) (h.vector.of_le (by simp)) ν).1
  have hW : Graph.ColumnC1 W p := entranceWordColumn_C1 q t d₀ g α x ht hn hI hg hg' h
  have hbal := entrance_lower_signed_balance q t d₀ g cut ν x α ht hb hy
    (hg.of_le (by decide)) h0 hgb h hG hW
  rw [lower_remaining_from_actual_rows (hG.smooth hW) h.valid.base.eigen
    (fun i => (h.valid.slope i).2)] at hbal
  exact hbal

end MHDFourCusp.MHD.PressureWord.Top
