import MHDFourCusp.TiltedRestart27Coordinates
import ImplicitBranch

/-!
# Joint inversion at and below an incoming cusp

The whole graph is in a relative neighborhood from below on
which physical pressure gives a continuous coordinate. On the
open incoming side this coordinate is as regular as the chart.
The proof at the upper endpoint uses the cubic modulus, without
dividing by the spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff


open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)
open Tube (Labels)
open PressureWord.Top.Joint.Fiber.Roof (since past)

def replaceLast (f : X → ℝ) (x : X) : X := (x.1,x.2.1,f x)

def physicalSide (T : Angles → ℝ) : Set X := {x | x.1 ≤ T x.2.1}

def timeSide (T : Angles → ℝ) (δ : ℝ) : Set X := {x | x.1 ∈ Ioc (T x.2.1-δ) (T x.2.1)}

def tubeImage (T : Angles → ℝ) (r δ : ℝ) (f : X → ℝ) : Set X :=
  {x | x ∈ timeSide T δ ∧ x.2.2 ∈ Ioo (f (x.1,x.2.1,-r)) (f (x.1,x.2.1,r))}

theorem replaceLast_smooth {n : ℕ} (hn : 1 ≤ n) {f A : X → ℝ} {p : X}
    (smooth : ContDiffAt ℝ n f (replaceLast A p))
    (nonzero : fderiv ℝ f (replaceLast A p) ea ≠ 0)
    (cts : ContinuousAt A p)
    (right : ∀ᶠ x in 𝓝 p, f (replaceLast A x) = x.2.2) : ContDiffAt ℝ n A p := by
  let x := replaceLast A p
  let R := replaceLast f
  let V := replaceLast A
  have one : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have sm : ContDiffAt ℝ n R x := contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk smooth)
  let a := ContinuousLinearMap.fst ℝ ℝ (Angles × ℝ)
  let b := (ContinuousLinearMap.fst ℝ Angles ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (Angles × ℝ))
  let Q := a.prod (b.prod (fderiv ℝ f x))
  have dx : HasFDerivAt R Q x := a.hasFDerivAt.prodMk
    (b.hasFDerivAt.prodMk (smooth.differentiableAt one).hasFDerivAt)
  have inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨t,z,l⟩ h
    change (t,z,fderiv ℝ f x (t,z,l)) = ((0,0,0) : X) at h
    have ht : t = 0 := congrArg Prod.fst h
    have hz : z = 0 := congrArg (fun w : X => w.2.1) h
    subst t z
    have hl : fderiv ℝ f x (0,0,l) = 0 := congrArg (fun w : X => w.2.2) h
    rw [show ((0,0,l) : X) = l • ea by simp [FullSine.ea],map_smul,smul_eq_mul] at hl
    rw [(mul_eq_zero.mp hl).resolve_right nonzero]
    rfl
  obtain ⟨J,hJ⟩ := Branch.derivative_equiv _ inj
  have dx' : HasFDerivAt R (J : X →L[ℝ] X) x := hJ.symm ▸ dx
  let I := sm.toPartialHomeomorph R dx' one
  have src : x ∈ I.source := sm.mem_toPartialHomeomorph_source dx' one
  have atp : R x = p := Prod.ext rfl (Prod.ext rfl right.self_of_nhds)
  have sy : ContDiffAt ℝ n I.symm p := atp ▸
    (show ContDiffAt ℝ n I.symm (R x) from sm.to_localInverse dx' one)
  have cv : ContinuousAt V p := continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk cts)
  refine sy.snd.snd.congr_of_eventuallyEq ?_
  filter_upwards [right,cv.preimage_mem_nhds (I.open_source.mem_nhds src)] with y hy hmem
  have eq : I (V y) = y := Prod.ext rfl (Prod.ext rfl hy)
  have inv := I.left_inv hmem
  rw [eq] at inv
  exact (congrArg (fun w : X => w.2.2) inv).symm


variable {T : Angles → ℝ} {r δ : ℝ} {f : X → ℝ}

theorem timeSide_mem (c : Continuous T) {x : X} (h : x ∈ timeSide T δ) :
    timeSide T δ ∈ 𝓝[physicalSide T] x := by
  let H := fun y : X => T y.2.1 - δ
  have ch : Continuous H := (c.comp continuous_snd.fst).sub continuous_const
  have ev := (ch.continuousAt (x := x)).eventually_lt continuousAt_fst h.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ev] with y hy ht
  exact ⟨ht,hy⟩

theorem tubeImage_mem (c : Continuous T) (hr : 0 < r)
    (cx : ∀ a ∈ Labels r, ContinuousOn (fun x : X => f (x.1,x.2.1,a)) (timeSide T δ))
    {x : X} (h : x ∈ tubeImage T r δ f) :
    tubeImage T r δ f ∈ 𝓝[physicalSide T] x := by
  have mem := timeSide_mem c h.1
  have span : -r ≤ r := by linarith only [hr]
  have left := (cx _ (left_mem_Icc.mpr span) x h.1).mono_of_mem_nhdsWithin mem
  have right := (cx _ (right_mem_Icc.mpr span) x h.1).mono_of_mem_nhdsWithin mem
  have last : ContinuousWithinAt (fun y : X => y.2.2) (physicalSide T) x :=
    continuous_snd.snd.continuousWithinAt
  filter_upwards [mem,left.tendsto.eventually_lt last.tendsto h.2.1,
    last.tendsto.eventually_lt right.tendsto h.2.2] with y hy low high
  exact ⟨hy,low,high⟩

theorem tubeImage_interior (c : Continuous T)
    {x : X} (h : tubeImage T r δ f ∈ 𝓝[physicalSide T] x)
    (past : x.1 < T x.2.1) : tubeImage T r δ f ∈ 𝓝 x := by
  have ev := continuousAt_fst.eventually_lt ((c.comp continuous_snd.fst).continuousAt (x := x)) past
  have mem : physicalSide T ∈ 𝓝 x := by
    filter_upwards [ev] with y hy
    exact le_of_lt hy
  rwa [nhdsWithin_eq_nhds.mpr mem] at h

theorem continuous_cubic {c : ℝ} (hc : 0 < c) {A : X → ℝ}
    (cx : ∀ a ∈ Labels r, ContinuousOn (fun x : X => f (x.1,x.2.1,a)) (timeSide T δ))
    (left : ∀ x ∈ tubeImage T r δ f, A x ∈ Labels r ∧ f (replaceLast A x) = x.2.2)
    (cost : ∀ x ∈ tubeImage T r δ f, ∀ a ∈ Labels r,
      c*|A x-a|^3 ≤ |x.2.2-f (x.1,x.2.1,a)|) :
    ContinuousOn A (tubeImage T r δ f) := by
  intro p hp
  have a := (left p hp).1
  have cts := (cx _ a p hp.1).mono
    (show tubeImage T r δ f ⊆ timeSide T δ from fun _ h => h.1)
  have edge : Tendsto (fun x : X => |x.2.2-f (x.1,x.2.1,A p)|)
      (𝓝[tubeImage T r δ f] p) (𝓝 0) := by
    have s : ContinuousWithinAt (fun x : X => x.2.2) (tubeImage T r δ f) p :=
      continuous_snd.snd.continuousWithinAt
    have target : |p.2.2-f (p.1,p.2.1,A p)| = 0 :=
      abs_eq_zero.mpr (sub_eq_zero.mpr (left p hp).2.symm)
    exact target ▸ (s.sub cts).abs.tendsto
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  filter_upwards [self_mem_nhdsWithin,edge.eventually (gt_mem_nhds (mul_pos hc (pow_pos hη 3)))]
    with y hy small
  rw [Real.dist_eq]
  exact (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    (lt_of_mul_lt_mul_left ((cost _ hy _ a).trans_lt small) hc.le)


variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
  {k M ε A H K l H' V t₀ : ℝ} {Y : Angles → ℝ}

def PressureNeighborhood (u : Development P₀) (i : Family) (ε : ℝ) (T Y : Angles → ℝ)
    (Φ : X → ℝ) (F : X → Q) (C : ℝ) : Prop :=
    let r := ε^8/2
    let δ := ε^50/16
    let W := past T (-(ε^8)) (ε^8) δ
    let f := Φ ∘ since T
    let q := fun x => (F (since T x)).1
    let Z := tubeImage T r δ f
    let U := fun x : X => incomingValue u T x.2.1 x.1 x.2.2
    let a := fun x => ((fixedEigen i).scaled ε).ℓ (U x)-C
    ContDiffOn ℝ 10 f W ∧ ContDiffOn ℝ 10 q W ∧
    (∀ z, Z ∈ 𝓝[physicalSide T] ((T z,z,Y z) : X)) ∧
    ContinuousOn a Z ∧ ContinuousOn U Z ∧
    ∀ x ∈ Z, a x ∈ Ioo (-r) r ∧
      f (replaceLast a x) = x.2.2 ∧ q (replaceLast a x) = U x ∧
      U x MHD.p = (ε*Pressure.slope i)*(a x+C) ∧
      (x.1 < T x.2.1 → Z ∈ 𝓝 x ∧ event x.1 x.2.2 x.2.1 ∈ u.dom ∧
        U x = u.sol (event x.1 x.2.2 x.2.1) ∧
        0 < fderiv ℝ f (replaceLast a x) ea ∧ ContDiffAt ℝ 10 a x ∧ ContDiffAt ℝ 10 U x)

theorem IncomingAt.neighborhood {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    {L : Angles → ℝ} (result : IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (st : ContDiff ℝ 10 T) :
    ∃ C : ℝ, PressureCoordinates u i k ε T Y L Φ F C ∧
      PressureNeighborhood u i ε T Y Φ F C := by
  obtain ⟨C,coords⟩ := result.coordinates he st
  refine ⟨C,coords,?_⟩
  obtain ⟨center,sx,sf,inv⟩ := coords
  have chart := result.1
  unfold PressureNeighborhood
  intro r δ W f q Z U a
  have hr : 0 < ε^8 := pow_pos he 8
  have hr' : 0 < r := half_pos hr
  have le : -r ≤ r := by linarith only [hr']
  have hδ : 0 < δ := div_pos (pow_pos he 50) (by norm_num)
  have left : -r ∈ Labels r := left_mem_Icc.mpr le
  have right : r ∈ Labels r := right_mem_Icc.mpr le
  have time (x) (h : x ∈ timeSide T δ) : x.1-T x.2.1 ∈ Ioc (-δ) 0 :=
    ⟨by linarith only [h.1],sub_nonpos.mpr h.2⟩
  have onW (x : X) (h : x ∈ timeSide T δ) (b) (hb : b ∈ Labels r) :
      ((x.1,x.2.1,b) : X) ∈ W := ⟨time x h,half_radius hr hb⟩
  have cx (b) (hb : b ∈ Labels r) :
      ContinuousOn (fun x : X => f (x.1,x.2.1,b)) (timeSide T δ) :=
    sx.continuousOn.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_const)).continuousOn (fun x hx => onW x hx b hb)
  have between (x) (hx : x ∈ Z) : a x ∈ Ioo (-r) r ∧
      f (replaceLast a x) = x.2.2 ∧ q (replaceLast a x) = U x ∧
      U x MHD.p = (ε*Pressure.slope i)*(a x+C) := by
    obtain ⟨mono,_,_,_,back,_,_,values⟩ := inv x.2.1 x.1 hx.1
    have mem : x.2.2 ∈ Icc (f (x.1,x.2.1,-r)) (f (x.1,x.2.1,r)) :=
      Ioo_subset_Icc_self hx.2
    have inside : a x ∈ Labels r := (back _ mem).1
    have ok : f (replaceLast a x) = x.2.2 := (back _ mem).2
    have low : -r < a x := by
      by_contra! fail
      have rel : f (replaceLast a x) ≤ f (x.1,x.2.1,-r) := mono.monotoneOn inside left fail
      exact (not_le.mpr hx.2.1) (ok ▸ rel)
    have high : a x < r := by
      by_contra! fail
      have rel : f (x.1,x.2.1,r) ≤ f (replaceLast a x) := mono.monotoneOn right inside fail
      exact (not_le.mpr hx.2.2) (ok ▸ rel)
    have eq : incomingValue u T x.2.1 x.1 (f (replaceLast a x)) = q (replaceLast a x) ∧
        incomingValue u T x.2.1 x.1 (f (replaceLast a x)) MHD.p =
          (ε*Pressure.slope i)*(a x+C) := (values _ inside).2
    rw [ok] at eq
    exact ⟨⟨low,high⟩,ok,eq.1.symm,eq.2⟩
  have cost (x) (hx : x ∈ Z) (l) (hl : l ∈ Labels r) :
      tubeLow i k/12*|a x-l|^3 ≤ |x.2.2-f (x.1,x.2.1,l)| := by
    obtain ⟨_,_,bij,_,_,modulus,_,values⟩ := inv x.2.1 x.1 hx.1
    have bound := modulus x.2.2 (Ioo_subset_Icc_self hx.2) _ (bij.mapsTo hl)
    rw [(values l hl).1] at bound
    exact bound
  have hc : 0 < tubeLow i k := by
    have levels := result.2
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,tube⟩ := levels 0
    exact (tube.2.1 (T 0-δ/2) ⟨sub_lt_sub_left (half_lt_self hδ) _,sub_lt_self _ (half_pos hδ)⟩).2.1.lo
  have ca : ContinuousOn a Z := continuous_cubic (div_pos hc (by norm_num)) cx
    (fun x hx => ⟨Ioo_subset_Icc_self (between x hx).1,(between x hx).2.1⟩) cost
  have cA : ContinuousOn (replaceLast a) Z :=
    continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk ca)
  have sub : MapsTo (replaceLast a) Z W :=
    fun x hx => onW _ hx.1 _ (Ioo_subset_Icc_self (between x hx).1)
  have cp : EqOn U (q ∘ replaceLast a) Z := fun x hx => (between x hx).2.2.1.symm
  refine ⟨sx,sf,?_,ca,(sf.continuousOn.comp cA sub).congr cp,?_⟩
  · intro z
    apply tubeImage_mem st.continuous hr' cx
    have timez : T z ∈ Ioc (T z-δ) (T z) := ⟨sub_lt_self _ hδ,le_rfl⟩
    have mono : StrictMonoOn (fun l => f (T z,z,l)) (Labels r) := (inv z (T z) timez).1
    have hl := (center z).1
    have eq : f (T z,z,L z) = Y z := by
      change Φ (T z-T z,z,L z) = Y z
      rw [sub_self]
      exact (center z).2
    refine ⟨timez,?_,?_⟩
    · exact (mono left (Ioo_subset_Icc_self hl) hl.1).trans_eq eq
    · exact eq.symm.trans_lt (mono (Ioo_subset_Icc_self hl) right hl.2)
  intro x hx
  obtain ⟨hl,eq,val,pressure⟩ := between x hx
  refine ⟨hl,eq,val,pressure,?_⟩
  intro lt
  have live : Z ∈ 𝓝 x := tubeImage_interior st.continuous
    (tubeImage_mem st.continuous hr' cx hx) lt
  have ht := time x hx.1
  have top : (x.1-T x.2.1,x.2.1,a x) ∈ openStrip (-(ε^8)) (ε^8) δ :=
    ⟨⟨ht.1,sub_neg.mpr lt⟩,half_radius hr (Ioo_subset_Icc_self hl)⟩
  have mem : event x.1 x.2.2 x.2.1 ∈ u.dom := by
    obtain ⟨⟨_,_,_,_,_,_,read,_⟩,_⟩ := chart
    have loc := (read _ top).2.1
    change event (T x.2.1+(x.1-T x.2.1)) (f (replaceLast a x)) x.2.1 ∈ u.dom at loc
    rwa [add_comm (T x.2.1),sub_add_cancel,eq] at loc
  have pin : W ∈ 𝓝 (replaceLast a x) := by
    have open' : IsOpen (openStrip (-(ε^8)) (ε^8) δ) :=
      isOpen_Ioo.prod (Roof.open_slab _ _)
    exact mem_of_superset ((Roof.since_smooth st).continuous.continuousAt.preimage_mem_nhds
      (open'.mem_nhds (show since T (replaceLast a x) ∈ _ from top))) (fun _ h => open_sub_closed _ _ _ h)
  have sxf : ContDiffAt ℝ 10 f (replaceLast a x) := sx.contDiffAt pin
  have pos : 0 < fderiv ℝ f (replaceLast a x) ea := by
    have path : HasDerivAt (fun l => ((x.1,x.2.1,l) : X)) ea (a x) :=
      (hasDerivAt_const (a x) x.1).prodMk
        ((hasDerivAt_const (a x) x.2.1).prodMk (hasDerivAt_id' (a x)))
    have diff := (sxf.differentiableAt (by decide)).hasFDerivAt
    have comp := diff.comp_hasDerivAt (a x) path
    have d : HasDerivAt (fun l => f (x.1,x.2.1,l))
        (fderiv ℝ f (replaceLast a x) ea) (a x) := comp
    obtain ⟨⟨reg,_,_,_,_,_,_,_⟩,_,der,_⟩ := chart
    have read := closed_label_deriv (z := x.2.1) (F := F) reg (fun y hy => (der y hy).1)
      ht (half_radius hr (Ioo_subset_Icc_self hl))
    rw [d.unique read]
    exact (inv x.2.1 x.1 hx.1).2.2.2.2.2.2.1 lt _ (Ioo_subset_Icc_self hl)
  have smooth : ContDiffAt ℝ 10 a x := replaceLast_smooth (n := 10) (by decide)
    sxf pos.ne' (ca.continuousAt live) (by
      filter_upwards [live] with y hy
      exact (between y hy).2.1)
  have sA : ContDiffAt ℝ 10 (replaceLast a) x :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk smooth)
  refine ⟨live,mem,?_,pos,smooth,((sf.contDiffAt pin).comp x sA).congr_of_eventuallyEq ?_⟩
  · exact if_pos lt
  filter_upwards [live] with y hy
  exact cp hy

theorem Incoming.neighborhood (result : Incoming u i b k M ε A H K l H' V t₀ T Y)
    (he : 0 < ε) (st : ContDiff ℝ 10 T) :
    ∃ (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ) (C : ℝ),
    ClosedPressureChart u i b k M ε T Y L Φ F G ∧
    let r := ε^8/2
    let δ := ε^50/16
    let W := past T (-(ε^8)) (ε^8) δ
    let f := Φ ∘ since T
    let q := fun x => (F (since T x)).1
    let Z := tubeImage T r δ f
    let U := fun x : X => incomingValue u T x.2.1 x.1 x.2.2
    let a := fun x => ((fixedEigen i).scaled ε).ℓ (U x)-C
    ContDiffOn ℝ 10 f W ∧ ContDiffOn ℝ 10 q W ∧
    (∀ z, Z ∈ 𝓝[physicalSide T] ((T z,z,Y z) : X)) ∧
    ContinuousOn a Z ∧ ContinuousOn U Z ∧
    ∀ x ∈ Z, a x ∈ Ioo (-r) r ∧
      f (replaceLast a x) = x.2.2 ∧ q (replaceLast a x) = U x ∧
      U x MHD.p = (ε*Pressure.slope i)*(a x+C) ∧
      (x.1 < T x.2.1 → Z ∈ 𝓝 x ∧ event x.1 x.2.2 x.2.1 ∈ u.dom ∧
        U x = u.sol (event x.1 x.2.2 x.2.1) ∧
        0 < fderiv ℝ f (replaceLast a x) ea ∧ ContDiffAt ℝ 10 a x ∧ ContDiffAt ℝ 10 U x) := by
  obtain ⟨Φ,F,G,L,h⟩ := result
  obtain ⟨C,_,hC⟩ := h.neighborhood he st
  exact ⟨Φ,F,G,L,C,h.1,hC⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end


#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.replaceLast_smooth
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.continuous_cubic
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.Incoming.neighborhood
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.IncomingAt.neighborhood
