import EntryJet
import TimeExchange
import Physical
import Embedding
import EntryLipschitz
import EntryChart
import EntryEquation
import EntryCompare
import EntryDensity
import SpatialWords

/-!
# Differentiating a product with a prescribed total order

Every derivative of an operator applied to a vector is the sum of two
products. Both use the same total order. The inequality on that order
ensures that one factor always lies in the bounded range.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I κ D E F : Type*} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

omit [DecidableEq κ] in
theorem add_dir (e : κ → D) (j : κ) {f g : D → E} {a : D}
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a) :
    (fun y => directional e j f y + directional e j g y) =ᶠ[𝓝 a]
      directional e j (fun y => f y + g y) := by
  filter_upwards [diff_near hf,diff_near hg] with y h k
  exact (DFunLike.congr_fun (h.hasFDerivAt.add k.hasFDerivAt).fderiv (e j)).symm

theorem Jet.add {f g : I → D → E} (h : Jet e t x z δ K p n m u v)
    (k : Jet e t x z δ K p n m f g) :
    Jet e t x z δ K p n m (fun i a => u i a + f i a) (fun i a => v i a + g i a) := by
  induction n generalizing p m u v f g with
  | zero =>
    exact jet_zero (fun i => (h.left i).add (k.left i))
      (fun i => (h.right i).add (k.right i)) (h.value.add k.value)
  | succ n ih =>
    apply jet_step (fun i => (h.left i).add (k.left i))
      (fun i => (h.right i).add (k.right i)) (h.value.add k.value)
    intro j hj
    exact (ih (h.dir j hj) (k.dir j hj)).congr
      (fun i => add_dir e j (h.left i) (k.left i))
      (fun i => add_dir e j (h.right i) (k.right i))

omit [DecidableEq κ] in
theorem apply_dir (e : κ → D) (j : κ) {A : D → E →L[ℝ] F} {f : D → E} {a : D}
    (hA : ContDiffAt ℝ ∞ A a) (hf : ContDiffAt ℝ ∞ f a) :
    (fun y => A y (directional e j f y) + directional e j A y (f y)) =ᶠ[𝓝 a]
      directional e j (fun y => A y (f y)) := by
  filter_upwards [diff_near hA,diff_near hf] with y h k
  exact (DFunLike.congr_fun (h.hasFDerivAt.clm_apply k.hasFDerivAt).fderiv (e j)).symm

theorem Jet.apply {A B : I → D → E →L[ℝ] F} (h : Jet e t x z δ K p n m A B)
    (k : Jet e t x z δ K q n m u v) (hp : p+q+n ≤ 2*K+1) :
    Jet e t x z δ K (p+q) n m (fun i a => A i a (u i a)) (fun i a => B i a (v i a)) := by
  induction n generalizing p q m A B u v with
  | zero =>
    exact jet_zero (fun i => (h.left i).clm_apply (k.left i))
      (fun i => (h.right i).clm_apply (k.right i)) (h.value.apply k.value (by omega))
  | succ n ih =>
    apply jet_step (fun i => (h.left i).clm_apply (k.left i))
      (fun i => (h.right i).clm_apply (k.right i)) (h.value.apply k.value (by omega))
    intro j hj
    have s := ih (h.weaken le_rfl (Nat.le_succ n) (Nat.sub_le m (fee t j)))
      (k.dir j hj) (by omega)
    have r := ih (h.dir j hj)
      (k.weaken le_rfl (Nat.le_succ n) (Nat.sub_le m (fee t j))) (by omega)
    rw [show p+1+q = p+q+1 by omega] at r
    exact (s.add r).congr (fun i => apply_dir e j (h.left i) (k.left i))
      (fun i => apply_dir e j (h.right i) (k.right i))

end
end Cusp.Entry

/-!
# The first spatial derivative and the time budget

Moving the origin of the order count by one is exact. In particular it
does not cost another derivative to treat all first derivatives as one
field. An occurrence of time may be moved to the beginning of the word.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {κ E : Type} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

omit [DecidableEq κ] [NormedSpace ℝ E] in
theorem control_shift {f g : I → E} :
    Control δ (K+1) (p+1) f g ↔ Control δ K p f g := by
  simp only [Control,Nat.add_le_add_iff_right]

theorem jet_shift :
    Jet e t x z δ (K+1) (p+1) n m u v ↔ Jet e t x z δ K p n m u v := by
  constructor
  · intro h
    refine ⟨h.left,h.right,?_⟩
    intro α ha hb
    have b := h.bound α ha hb
    rw [show p+1+α.length = p+α.length+1 by omega] at b
    exact control_shift.mp b
  · intro h
    refine ⟨h.left,h.right,?_⟩
    intro α ha hb
    rw [show p+1+α.length = p+α.length+1 by omega]
    exact control_shift.mpr (h.bound α ha hb)

theorem Jet.less (h : Jet e t x z δ (K+1) 0 n m u v) :
    Jet e t x z δ K 0 n m u v :=
  jet_shift.mp (h.weaken (show 0 ≤ 0+1 by decide) le_rfl le_rfl)

theorem Jet.all_times (h : Jet e t x z δ K p n n u v) :
    Jet e t x z δ K p n m u v :=
  ⟨h.left,h.right,fun α ha _ => h.bound α ha ((List.count_le_length).trans ha)⟩

theorem add_time (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (h : Jet e t x z δ (K+1) 0 (n+1) m u v)
    (ht : Jet e t x z δ K 0 n m
      (fun i => directional e t (u i)) (fun i => directional e t (v i))) :
    Jet e t x z δ (K+1) 0 (n+1) (m+1) u v := by
  refine ⟨h.left,h.right,?_⟩
  intro α ha hb
  by_cases hm : t ∈ α
  · have hp := List.count_pos_iff.mpr hm
    have hl := List.length_erase_of_mem hm
    have ht' := (jet_shift.mpr ht).bound (α.erase t) (by omega)
      (by rw [List.count_erase_self]; omega)
    have he (f : D → E) (hf : ContDiff ℝ ∞ f) :
        mixed e (α.erase t) (directional e t f) = mixed e α f :=
      (ValueRate.commute e t _ hf).symm.trans (StripNorm.mixed_remove e hm hf).symm
    have hp' : 0 < α.length := List.length_pos_of_mem hm
    rw [show 0+1+(α.erase t).length = 0+α.length by omega] at ht'
    simp only [he _ (hu _), he _ (hv _)] at ht'
    exact ht'
  · exact h.bound α ha (by simp [List.count_eq_zero_of_not_mem hm])

end
end Cusp.Entry

/-!
# Products and arrays of jets

Differentiating a tuple in one direction commutes with taking its
components. The time count and the total order are therefore unchanged
when a finite family of estimates is assembled into a single estimate.
-/
namespace Cusp.Entry
open Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I κ D E F : Type*} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p n m : ℕ}

omit [DecidableEq κ] in
theorem dir_prod (e : κ → D) (j : κ) {a : D} {f : D → E} {u : D → F}
    (hf : ContDiffAt ℝ ∞ f a) (hu : ContDiffAt ℝ ∞ u a) :
    (fun b => (directional e j f b,directional e j u b)) =ᶠ[𝓝 a]
      directional e j (fun y => (f y,u y)) := by
  filter_upwards [diff_near hf,diff_near hu] with b hb hb'
  exact (DFunLike.congr_fun (hb.hasFDerivAt.prodMk hb'.hasFDerivAt).fderiv (e j)).symm

theorem Jet.prod {f g : I → D → E} {u v : I → D → F}
    (h : Jet e t x z δ K p n m f g) (h' : Jet e t x z δ K p n m u v) :
    Jet e t x z δ K p n m (fun i y => (f i y,u i y)) (fun i y => (g i y,v i y)) := by
  induction n generalizing p m f g u v with
  | zero =>
    exact jet_zero (fun i => (h.left i).prodMk (h'.left i))
      (fun i => (h.right i).prodMk (h'.right i)) (h.value.prod h'.value)
  | succ n ih =>
    refine jet_step (fun i => (h.left i).prodMk (h'.left i))
      (fun i => (h.right i).prodMk (h'.right i)) (h.value.prod h'.value) ?_
    intro j hj
    exact (ih (h.dir j hj) (h'.dir j hj)).congr
      (fun i => dir_prod e j (h.left i) (h'.left i))
      (fun i => dir_prod e j (h.right i) (h'.right i))

omit [DecidableEq κ] in
theorem dir_pi {ι : Type*} [Fintype ι] (e : κ → D) (j : κ) {a : D} {f : D → ι → E}
    (hf : ContDiffAt ℝ ∞ f a) (r : ι) :
    directional e j (fun y => f y r) =ᶠ[𝓝 a] fun y => directional e j f y r := by
  filter_upwards [diff_near hf] with b hb
  exact DFunLike.congr_fun (hasFDerivAt_pi'.mp hb.hasFDerivAt r).fderiv (e j)

theorem jet_pi {ι : Type*} [Fintype ι] {u v : I → D → ι → E}
    (h : ∀ j, Jet e t x z δ K p n m (fun i y => u i y j) (fun i y => v i y j)) :
    Jet e t x z δ K p n m u v := by
  induction n generalizing p m u v with
  | zero =>
    exact jet_zero (fun i => contDiffAt_pi.mpr fun j => (h j).left i)
      (fun i => contDiffAt_pi.mpr fun j => (h j).right i) (control_pi fun j => (h j).value)
  | succ n ih =>
    have hu (i) : ContDiffAt ℝ ∞ (u i) (x i) := contDiffAt_pi.mpr fun j => (h j).left i
    have hv (i) : ContDiffAt ℝ ∞ (v i) (z i) := contDiffAt_pi.mpr fun j => (h j).right i
    refine jet_step hu hv (control_pi fun j => (h j).value) ?_
    intro j hj
    apply ih
    intro r
    exact ((h r).dir j hj).congr (fun i => dir_pi e j (hu i) r)
      (fun i => dir_pi e j (hv i) r)

theorem jet_const (w : E) :
    Jet e t x z δ K p n m (fun _ _ => w) (fun _ _ => w) := by
  induction n generalizing p m w with
  | zero =>
    refine jet_zero (fun _ => contDiffAt_const) (fun _ => contDiffAt_const)
      ⟨‖w‖,norm_nonneg _,fun i => ⟨le_rfl,fun _ => le_rfl,?_⟩⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (abs_nonneg _)
  | succ n ih =>
    refine jet_step (fun _ => contDiffAt_const) (fun _ => contDiffAt_const)
      ⟨‖w‖,norm_nonneg _,fun i => ⟨le_rfl,fun _ => le_rfl,?_⟩⟩ ?_
    · rw [sub_self,norm_zero]
      exact mul_nonneg (norm_nonneg _) (abs_nonneg _)
    · intro j _
      have he : directional e j (fun _ => w) = (fun _ => 0) := by
        funext y
        rw [directional,fderiv_const_apply,ContinuousLinearMap.zero_apply]
      rw [he]
      exact ih 0

end
end Cusp.Entry

/-!
# One graph derivative of a physical derivative

The new physical direction is appended to the word. The coefficient
of the longitudinal correction includes the derivative of the old
label coordinate.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {κ E : Type} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

open FromGraph
variable {a : κ} {l : D →L[ℝ] ℝ} {φ ψ : D → ℝ}

def pulled (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) (φ : D → ℝ)
    (u : D → E) (α : List κ) : D → E :=
  mixed e α u ∘ graphMap e a l φ

omit [DecidableEq κ] in
theorem pulled_smooth (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) {f : D → E}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (α : List κ) :
    ContDiff ℝ ∞ (pulled e a l φ f α) :=
  (Composition.smooth e α hf).comp
    (contDiff_id.add ((hφ.sub l.contDiff).smul contDiff_const))

omit [DecidableEq κ] in
theorem pulled_dir (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) {f : D → E}
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (α : List κ) (j : κ) (w : D) :
    directional e j (pulled e a l φ f α) w =
      pulled e a l φ f (α ++ [j]) w +
      (directional e j φ w + -l (e j)) • pulled e a l φ f (α ++ [a]) w := by
  have h := graphMap_deriv e a l ((contDiff_infty_iff_fderiv.mp hφ).1 w)
  have g := (contDiff_infty_iff_fderiv.mp (Composition.smooth e α hf)).1 (graphMap e a l φ w)
  have he := DFunLike.congr_fun (g.hasFDerivAt.comp w h).fderiv (e j)
  change directional e j (pulled e a l φ f α) w =
    fderiv ℝ (mixed e α f) (graphMap e a l φ w)
      (e j + (directional e j φ w - l (e j)) • e a) at he
  rw [he,map_add,map_smul,sub_eq_add_neg]
  unfold pulled
  rw [Embedding.mixed_append,Embedding.mixed_append]
  rfl

end
end Cusp.Entry

/-!
# A smooth function of the physical data

At the undifferentiated level we use compactness for a Lipschitz
constant. At each further step the derivative of the outer function
has order zero and acts on one differentiated field.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

universe w
variable {I κ D : Type*} {E F : Type w} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

omit [DecidableEq κ] in
theorem comp_dir (e : κ → D) (j : κ) {f : D → E} {a : D} {G : E → F}
    (hf : ContDiffAt ℝ ∞ f a) (hG : ContDiffAt ℝ ∞ G (f a)) :
    (fun y => fderiv ℝ G (f y) (directional e j f y)) =ᶠ[𝓝 a]
      directional e j (G ∘ f) := by
  filter_upwards [diff_near hf,hf.continuousAt.eventually (diff_near hG)] with y h k
  exact (DFunLike.congr_fun (fderiv_comp y k h) (e j)).symm

theorem Jet.comp {B : Set E} {G : E → F}
    (h : Jet e t x z δ K 0 n m u v) (hn : n ≤ 2*K+1)
    (hb : IsCompact B) (hu : ∀ i, u i (x i) ∈ B) (hv : ∀ i, v i (z i) ∈ B)
    (hG : ∀ a ∈ B, ContDiffAt ℝ ∞ G a) :
    Jet e t x z δ K 0 n m (fun i => G ∘ u i) (fun i => G ∘ v i) := by
  induction n generalizing F G m with
  | zero =>
    exact jet_zero (fun i => (hG _ (hu i)).comp _ (h.left i))
      (fun i => (hG _ (hv i)).comp _ (h.right i)) (h.value.comp hb hu hv hG)
  | succ n ih =>
    apply jet_step (fun i => (hG _ (hu i)).comp _ (h.left i))
      (fun i => (hG _ (hv i)).comp _ (h.right i)) (h.value.comp hb hu hv hG)
    intro j hj
    have hd : ∀ a ∈ B, ContDiffAt ℝ ∞ (fderiv ℝ G) a :=
      fun a ha => (hG _ ha).fderiv_right (m := ∞) (by simp)
    have hc := ih (h.weaken le_rfl (Nat.le_succ n) (Nat.sub_le m (fee t j))) (by omega) hd
    exact (hc.apply (h.dir j hj) (by omega)).congr
      (fun i => comp_dir e j (h.left i) (hG _ (hu i)))
      (fun i => comp_dir e j (h.right i) (hG _ (hv i)))

end
end Cusp.Entry

/-!
# Smooth dependence of the graph variables on the physical first derivatives

The only division in the reconstruction is by the longitudinal
derivative of the label. Once the slope is known, the eigenvector
is evaluated at the physical value and that slope.
-/
namespace Cusp.FromGraph
open Normal
open scoped ContDiff
noncomputable section

variable {ι E κ D : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Symbols ι E} {a : κ} {p : E × (κ → E)}

theorem recover_smooth [Fintype ι] (y : ι → κ) (hp : s.ℓ (p.2 a) ≠ 0)
    (hr : ContDiffAt ℝ ∞ s.R (Symbols.uk (recover a y s p))) :
    ContDiffAt ℝ ∞ (recover a y s) p := by
  have h : ContDiffAt ℝ ∞ id p := contDiffAt_id
  have hd (i : κ) : ContDiffAt ℝ ∞ (fun z : E × (κ → E) => z.2 i) p :=
    contDiffAt_pi.mp h.snd i
  have hl (i : κ) : ContDiffAt ℝ ∞ (fun z : E × (κ → E) => s.ℓ (z.2 i)) p :=
    s.ℓ.contDiff.contDiffAt.comp p (hd i)
  have hk (i : ι) : ContDiffAt ℝ ∞ (fun z => entrySlope a y s z i) p :=
    ((hl (y i)).div (hl a) hp).neg
  have hK : ContDiffAt ℝ ∞ (entrySlope a y s) p := contDiffAt_pi.mpr hk
  have hR : ContDiffAt ℝ ∞ (fun z : E × (κ → E) => s.R (z.1, entrySlope a y s z)) p :=
    hr.comp p (h.fst.prodMk hK)
  exact h.fst.prodMk ((((hl a).inv hp).prodMk hK).prodMk
    (((hd a).sub ((hl a).smul hR)).prodMk
      (contDiffAt_pi.mpr fun i => (hd (y i)).add ((hk i).smul (hd a)))))

theorem phiRate_smooth [NormedAddCommGroup D] [NormedSpace ℝ D]
    (l : D →L[ℝ] ℝ) (e : κ → D) (i : κ) (hp : s.ℓ (p.2 a) ≠ 0) :
    ContDiffAt ℝ ∞ (phiRate a l e s i) p := by
  have hl (j : κ) : ContDiffAt ℝ ∞ (fun z : E × (κ → E) => s.ℓ (z.2 j)) p :=
    s.ℓ.contDiff.contDiffAt.comp p (contDiffAt_pi.mp (contDiffAt_id (x := p)).snd j)
  have hc : ContDiffAt ℝ ∞ (fun _ => l (e i)) p := contDiffAt_const
  exact hc.add ((hc.sub (hl i)).div (hl a) hp)

end
end Cusp.FromGraph

/-!
# Elimination of all physical time derivatives

The induction parameter counts occurrences of the time direction,
not the length of the word. The differentiated spatial data keep
their original order throughout this induction.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {κ E : Type} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

open FromGraph
variable {ι : Type} [Fintype ι] {a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {A : E → E →L[ℝ] E}

theorem Jet.spatial (h : Jet e t x z δ (K+1) 0 (n+1) m u v)
    (ha : a ≠ t) (hy : ∀ j, y j ≠ t) :
    Jet e t x z δ K 0 n m (fun i => spatialJet e a y (u i))
      (fun i => spatialJet e a y (v i)) := by
  have dir (j : κ) (hj : j ≠ t) : Jet e t x z δ K 0 n m
      (fun i => directional e j (u i)) (fun i => directional e j (v i)) := by
    have h0 : fee t j = 0 := if_neg hj
    have hd := jet_shift.mp (h.dir j (by rw [h0]; exact Nat.zero_le _))
    rwa [h0,Nat.sub_zero] at hd
  have f : Jet e t x z δ K 0 n m u v := h.less.weaken le_rfl (Nat.le_succ _) le_rfl
  have Y : Jet e t x z δ K 0 n m
      (fun i w j => directional e (y j) (u i) w)
      (fun i w j => directional e (y j) (v i) w) := jet_pi (fun j => dir _ (hy j))
  exact f.prod ((dir a ha).prod Y)

set_option maxHeartbeats 1000000 in
theorem physical_times {B : Set (E × E × (ι → E))}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (ha : a ≠ t) (hy : ∀ j, y j ≠ t)
    (eq : ∀ i, directional e t (u i) =ᶠ[𝓝 (x i)] evolution b A ∘ spatialJet e a y (u i))
    (ref : ∀ i, directional e t (v i) =ᶠ[𝓝 (z i)] evolution b A ∘ spatialJet e a y (v i))
    (hb : IsCompact B) (here : ∀ i, spatialJet e a y (u i) (x i) ∈ B)
    (there : ∀ i, spatialJet e a y (v i) (z i) ∈ B)
    (hA : ∀ p ∈ B, ContDiffAt ℝ ∞ A p.1)
    (hD : ∀ p ∈ B, ∀ i, ContDiffAt ℝ ∞ (b.D i) p.1)
    (hn : n ≤ 2*K+1) (h : Jet e t x z δ (K+1) 0 (n+1) 0 u v) (m : ℕ) :
    Jet e t x z δ (K+1) 0 (n+1) m u v := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have reg : ∀ p ∈ B, ContDiffAt ℝ ∞ (evolution b A) p :=
      fun p hp => evolution_smooth (hA p hp) (hD p hp)
    have htime := (ih.spatial ha hy).comp hn hb here there reg
    exact add_time hu hv ih (htime.congr (fun i => (eq i).symm) (fun i => (ref i).symm))

end
end Cusp.Entry

/-!
# Spatial and temporal derivatives after a change of position

The order of a word on the physical field is charged before any
graph derivative is applied. Both types of derivative use the same
budget. A first derivative of the position has cost one.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {κ E : Type} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

open FromGraph
variable [Fintype κ] {ι : Type} {a : κ} {l : D →L[ℝ] ℝ}
  {φ ψ : I → D → ℝ} {b : Normal.Symbols ι E}

omit [Fintype κ] in
theorem Jet.smul {f g : I → D → ℝ} (h : Jet e t x z δ K p n m f g)
    (k : Jet e t x z δ K q n m u v) (hp : p+q+n ≤ 2*K+1) :
    Jet e t x z δ K (p+q) n m (fun i w => f i w • u i w) (fun i w => g i w • v i w) := by
  have c := jet_const (e := e) (t := t) (x := x) (z := z) (δ := δ)
    (K := K) (p := 0) (n := n) (m := m) ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E))
  have h' := c.apply h (by omega)
  rw [zero_add] at h'
  exact h'.apply k hp

def onGraph (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ) (φ : I → D → ℝ)
    (u : I → D → E) (i : I) := physicalJet e (u i) ∘ graphMap e a l (φ i)

theorem first_on_graph
    (step : ∀ α : List κ, α.length ≤ 1 →
      Jet e t x x δ (K+1) α.length n n
        (fun i => pulled e a l (φ i) (u i) α) (fun i => pulled e a l (ψ i) (v i) α)) :
    Jet e t x x δ K 0 n n (onGraph e a l φ u) (onGraph e a l ψ v) := by
  have h0 : Jet e t x x δ (K+1) 0 n n
      (fun i => pulled e a l (φ i) (u i) []) (fun i => pulled e a l (ψ i) (v i) []) :=
    step [] (by simp)
  have hd : Jet e t x x δ K 0 n n
      (fun i w j => pulled e a l (φ i) (u i) [j] w)
      (fun i w j => pulled e a l (ψ i) (v i) [j] w) := by
    apply jet_pi
    intro j
    exact jet_shift.mp (step [j] (by simp))
  exact h0.less.prod hd

theorem Jet.phi_rate {B : Set (E × (κ → E))}
    (h : Jet e t x x δ K 0 n n (onGraph e a l φ u) (onGraph e a l ψ v))
    (hn : n ≤ 2*K+1) (hb : IsCompact B)
    (here : ∀ i, onGraph e a l φ u i (x i) ∈ B)
    (there : ∀ i, onGraph e a l ψ v i (x i) ∈ B)
    (den : ∀ p ∈ B, b.ℓ (p.2 a) ≠ 0)
    (j : κ)
    (hp : ∀ i, directional e j (φ i) =ᶠ[𝓝 (x i)] phiRate a l e b j ∘ onGraph e a l φ u i)
    (hr : ∀ i, directional e j (ψ i) =ᶠ[𝓝 (x i)] phiRate a l e b j ∘ onGraph e a l ψ v i) :
    Jet e t x x δ (K+1) 1 n n
      (fun i => directional e j (φ i)) (fun i => directional e j (ψ i)) := by
  have reg : ∀ w ∈ B, ContDiffAt ℝ ∞ (phiRate a l e b j) w :=
    fun w hw => phiRate_smooth l e j (den w hw)
  exact jet_shift.mpr ((h.comp hn hb here there reg).congr
    (fun i => (hp i).symm) (fun i => (hr i).symm))

set_option maxHeartbeats 1800000 in
theorem lift_words {B : Set (E × (κ → E))}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hb : IsCompact B) (here : ∀ i, onGraph e a l φ u i (x i) ∈ B)
    (there : ∀ i, onGraph e a l ψ v i (x i) ∈ B)
    (den : ∀ p ∈ B, b.ℓ (p.2 a) ≠ 0)
    (hp : ∀ i j, directional e j (φ i) =ᶠ[𝓝 (x i)] phiRate a l e b j ∘ onGraph e a l φ u i)
    (hr : ∀ i j, directional e j (ψ i) =ᶠ[𝓝 (x i)] phiRate a l e b j ∘ onGraph e a l ψ v i)
    (hn : n ≤ 2*K+1)
    (h : Jet e t (fun i => graphMap e a l (φ i) (x i)) (fun i => graphMap e a l (ψ i) (x i))
      δ (K+1) 0 (n+1) (n+1) u v) (m : ℕ) (α : List κ) (hα : α.length + m ≤ n+1) :
    Jet e t x x δ (K+1) α.length m m
      (fun i => pulled e a l (φ i) (u i) α) (fun i => pulled e a l (ψ i) (v i) α) := by
  have val (β : List κ) (hβ : β.length ≤ n+1) :
      Control δ (K+1) β.length (fun i => pulled e a l (φ i) (u i) β (x i))
        (fun i => pulled e a l (ψ i) (v i) β (x i)) := by
    have w := h.bound β hβ (List.count_le_length.trans hβ)
    rw [zero_add] at w
    exact w
  induction m generalizing α with
  | zero =>
    exact jet_zero (fun i => (pulled_smooth e a l (hφ i) (hu i) α).contDiffAt)
      (fun i => (pulled_smooth e a l (hψ i) (hv i) α).contDiffAt) (val α hα)
  | succ m ih =>
    have hg := first_on_graph (n := m) (e := e) (a := a) (l := l) (φ := φ) (ψ := ψ)
      (u := u) (v := v) (K := K) (δ := δ) (x := x) (t := t) (fun β hβ => ih β (by omega))
    refine jet_step (fun i => (pulled_smooth e a l (hφ i) (hu i) α).contDiffAt)
      (fun i => (pulled_smooth e a l (hψ i) (hv i) α).contDiffAt) (val α (by omega)) ?_
    intro j _
    have hd := hg.phi_rate (by omega) hb here there den j (fun i => hp i j) (fun i => hr i j)
    have hc := hd.add (jet_const (-l (e j)))
    have step (k : κ) : Jet e t x x δ (K+1) (α.length+1) m m
        (fun i => pulled e a l (φ i) (u i) (α ++ [k]))
        (fun i => pulled e a l (ψ i) (v i) (α ++ [k])) := by
      simpa only [List.length_append,List.length_cons,List.length_nil] using
        ih (α ++ [k]) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    have h0 : Jet e t x x δ K 0 m m
        (fun i w => directional e j (φ i) w + -l (e j))
        (fun i w => directional e j (ψ i) w + -l (e j)) := jet_shift.mp hc
    have sm := h0.smul (jet_shift.mp (step a)) (by omega)
    rw [zero_add] at sm
    have total := (step j).add (jet_shift.mpr sm)
    exact total.all_times.congr
      (fun i => Eventually.of_forall (fun w => (pulled_dir e a l (hφ i) (hu i) α j w).symm))
      (fun i => Eventually.of_forall (fun w => (pulled_dir e a l (hψ i) (hv i) α j w).symm))

end
end Cusp.Entry

/-!
# From purely spatial physical data to the ordinary graph energy

The index may range over many points, times and solutions. All the
constants below are common to that family. No mixed time derivative
of a perturbation occurs in the smallness hypothesis.
-/
namespace Cusp.Entry
open FromGraph Frame Set Chain StripNorm
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Geometric and smooth reference bounds on a regular comparison
region. The two charts need not take the same physical position. -/
structure RegularPair (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (l : D →L[ℝ] ℝ) (A : E → E →L[ℝ] E) (U₀ : E) (x : I → D) (K N : ℕ)
    (u v : I → D → E) (φ ψ : I → D → ℝ) (q r : I → D → Q ι E) where
  order : N ≤ 2*K+1
  label : a ≠ t
  transverse : ∀ j, y j ≠ t
  actual : ∀ i, ChartData e t a y b (q i) (r i) (φ i) l (u i) A U₀ (x i)
  reference : ∀ i, ChartData e t a y b (r i) (r i) (ψ i) l (v i) A U₀ (x i)
  hu : ∀ i, ContDiff ℝ ∞ (u i)
  hv : ∀ i, ContDiff ℝ ∞ (v i)
  hφ : ∀ i, ContDiff ℝ ∞ (φ i)
  hψ : ∀ i, ContDiff ℝ ∞ (ψ i)
  hq : ∀ i, ContDiff ℝ ∞ (q i)
  hr : ∀ i, ContDiff ℝ ∞ (r i)
  L : ℝ
  left : ∀ i, |φ i (x i)| ≤ L
  right : ∀ i, |ψ i (x i)| ≤ L
  c : ℝ
  positive : 0 < c
  slope : ∀ i s, s ∈ Icc (0:ℝ) 1 →
    c ≤ b.ℓ (mixed e [a] (v i) (fiberPoint e a l (φ i) (ψ i) (x i) s))
  along : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i s, s ∈ Icc (0:ℝ) 1 →
    ‖mixed e [a] (mixed e α (v i)) (fiberPoint e a l (φ i) (ψ i) (x i) s)‖ ≤ L
  stored : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
    ‖mixed e α (v i) (graphMap e a l (ψ i) (x i))‖ ≤ L
  P : Set (E × E × (ι → E))
  compact : IsCompact P
  physical : ∀ i, spatialJet e a y (u i) (graphMap e a l (φ i) (x i)) ∈ P
  plane : ∀ i, spatialJet e a y (v i) (graphMap e a l (ψ i) (x i)) ∈ P
  hA : ∀ p ∈ P, ContDiffAt ℝ ∞ A p.1
  hD : ∀ p ∈ P, ∀ j, ContDiffAt ℝ ∞ (b.D j) p.1
  B : Set (E × (κ → E))
  closed : IsCompact B
  here : ∀ i, onGraph e a l φ u i (x i) ∈ B
  there : ∀ i, onGraph e a l ψ v i (x i) ∈ B
  den : ∀ p ∈ B, b.ℓ (p.2 a) ≠ 0
  hR : ∀ p ∈ B, ContDiffAt ℝ ∞ b.R (Normal.Symbols.uk (recover a y b p))

variable {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {δ : I → ℝ} {K N : ℕ}
  {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}

/-- Both physical fields are evaluated at the actual position.
The reference at its own position enters only in the proof. -/
def SpatialInput (e : κ → D) (t a : κ) (l : D →L[ℝ] ℝ) (x : I → D)
    (δ : I → ℝ) (K N : ℕ) (u v : I → D → E) (φ : I → D → ℝ) : Prop :=
  ∀ α : List κ, α.length ≤ N+1 → t ∉ α →
    Control δ (K+1) α.length (fun i => pulled e a l (φ i) (u i) α (x i))
      (fun i => pulled e a l (φ i) (v i) α (x i))

namespace RegularPair
variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
include w

omit [Fintype κ] [DecidableEq κ] in
theorem position (h : SpatialInput e t a l x δ K N u v φ) :
    Control δ (K+1) 0 (fun i => φ i (x i)) (fun i => ψ i (x i)) := by
  have eq (i : I) : b.ℓ (u i (graphMap e a l (φ i) (x i)) - U₀) =
      b.ℓ (v i (graphMap e a l (ψ i) (x i)) - U₀) := by
    have hu : (q i (x i)).1 = u i (graphMap e a l (φ i) (x i)) :=
      (w.actual i).physical.pull.eq_of_nhds
    have hv : (r i (x i)).1 = v i (graphMap e a l (ψ i) (x i)) :=
      (w.reference i).physical.pull.eq_of_nhds
    rw [← hu,← hv,(w.actual i).label.self_of_nhds,(w.reference i).label.self_of_nhds]
  exact position_control w.hv w.positive eq w.slope (h [] (by simp) (by simp)) w.right w.left

omit [Fintype κ] in
theorem mixed_physical (h : SpatialInput e t a l x δ K N u v φ) :
    Jet e t (fun i => graphMap e a l (φ i) (x i)) (fun i => graphMap e a l (ψ i) (x i))
      δ (K+1) 0 (N+1) (N+1) u v := by
  refine physical_times w.hu w.hv w.label w.transverse
    (fun i => (w.actual i).physical.entry_time) (fun i => (w.reference i).physical.entry_time)
    w.compact w.physical w.plane w.hA w.hD w.order ?_ _
  refine ⟨fun i => (w.hu i).contDiffAt,fun i => (w.hv i).contDiffAt,?_⟩
  intro α ha ht
  have hnt : t ∉ α := fun mem => (not_le.mpr (List.count_pos_iff.mpr mem)) ht
  rw [zero_add]
  exact shifted_control (w.position h) (fun i => Composition.smooth e α (w.hv i))
    (w.along α ha hnt) (h α ha hnt) (w.stored α ha hnt)

set_option maxHeartbeats 1500000 in
theorem graph (h : SpatialInput e t a l x δ K N u v φ) :
    Jet e t x x δ K 0 N N q r ∧ Jet e t x x δ K 0 N N φ ψ := by
  have base : Jet e t x x δ K 0 N N (onGraph e a l φ u) (onGraph e a l ψ v) := by
    apply first_on_graph
    intro α ha
    exact lift_words w.hu w.hv w.hφ w.hψ w.closed w.here w.there w.den
      (fun i => (w.actual i).entry_rate (w.hφ i) (w.hu i))
      (fun i => (w.reference i).entry_rate (w.hψ i) (w.hv i))
      w.order (w.mixed_physical h) N α (by omega)
  have reg : ∀ p ∈ w.B, ContDiffAt ℝ ∞ (recover a y b) p :=
    fun p hp => recover_smooth y (w.den p hp) (w.hR p hp)
  have main := (base.comp w.order w.closed w.here w.there reg).congr
    (u' := q) (v' := r)
    (fun i => ((w.actual i).entry_recover (w.hφ i) (w.hu i)).symm)
    (fun i => ((w.reference i).entry_recover (w.hψ i) (w.hv i)).symm)
  refine ⟨main,Jet.less ?_⟩
  have ext : Jet e t x x δ (K+1) 0 (N+1) (N+1) φ ψ := by
    refine jet_step (fun i => (w.hφ i).contDiffAt) (fun i => (w.hψ i).contDiffAt)
      (w.position h) ?_
    intro j _
    exact (base.phi_rate w.order w.closed w.here w.there w.den j
      (fun i => (w.actual i).entry_rate (w.hφ i) (w.hu i) j)
      (fun i => (w.reference i).entry_rate (w.hψ i) (w.hv i) j)).all_times
  exact ext.weaken le_rfl (Nat.le_succ _) (Nat.le_succ _)

end RegularPair

end
end Cusp.Entry

/-!
# The joint estimate and its integral on a closed slice or a collar

Each member of the comparison family is a point with both charts
attached. After selecting a common constant we can integrate over
any measured set of such points.
-/
namespace Cusp.Entry
open FromGraph Frame Set Chain StripNorm
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open MeasureTheory
variable {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {δ : I → ℝ} {K N : ℕ}
  {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}

namespace RegularPair
variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
include w

theorem word_control (h : SpatialInput e t a l x δ K N u v φ) (α : List κ) (ha : α.length ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖mixed e α (join (q i-r i) (φ i-ψ i)) (x i)‖ ≤ C * |δ i| := by
  obtain ⟨hq,hφ⟩ := w.graph h
  have ht : α.count t ≤ N := List.count_le_length.trans ha
  obtain ⟨C,hC,est⟩ := (hq.bound α ha ht).prod (hφ.bound α ha ht)
  refine ⟨C,hC,?_⟩
  intro i
  have hs : ContDiff ℝ ∞ (q i-r i) := (w.hq i).sub (w.hr i)
  have hf : ContDiff ℝ ∞ (φ i-ψ i) := (w.hφ i).sub (w.hψ i)
  rw [join_mixed e α hs hf,
    mixed_sub e α (w.hq i) (w.hr i),mixed_sub e α (w.hφ i) (w.hψ i)]
  exact (est i).2.2

theorem joint (h : SpatialInput e t a l x δ K N u v φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ α : List κ, α.length ≤ N →
      ‖mixed e α (join (q i-r i) (φ i-ψ i)) (x i)‖ ≤ C * |δ i| := by
  let W := ↥(words κ N)
  have part (a : W) := w.word_control h a.val (mem_words.mp a.property)
  choose C hC hbound using part
  refine ⟨∑ j, C j,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro i α ha
  let j : W := ⟨α,mem_words.mpr ha⟩
  have small : C j ≤ ∑ k, C k := Finset.single_le_sum (f := C) (fun k _ => hC k)
    (Finset.mem_univ j)
  exact (hbound j i).trans (mul_le_mul_of_nonneg_right small (abs_nonneg _))

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

set_option maxHeartbeats 1200000 in
theorem energy (h : SpatialInput e t a l x δ K N u v φ)
    (m : Measure Ω) [IsFiniteMeasure m] (X : ℝ → Ω → D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (S : Set Ω) (B : Ω → ℝ)
      (Q₁ : D → Q ι E) (f : D → ℝ), Continuous (X s) → MeasurableSet S →
      IntegrableOn (fun z => B z ^ 2) S m → ContDiff ℝ ∞ Q₁ → ContDiff ℝ ∞ f →
      (∀ z ∈ S, ∃ i, x i = X s z ∧ q i-r i = Q₁ ∧ φ i-ψ i = f ∧ |δ i| ≤ |B z|) →
      (∫ z in S, plain N e X (fun _ => Q₁) (fun _ => f) s z ∂m) ≤ C * ∫ z in S, B z ^ 2 ∂m := by
  obtain ⟨D₁,hD,point⟩ := w.joint h
  refine ⟨entryCost ι κ N * D₁^2,mul_nonneg (entryCost_nonneg _ _ _) (sq_nonneg _),?_⟩
  intro s S B Q₁ f hX hS hB hu hf select
  have he (z : Ω) : (D₁ * |B z|)^2 = D₁^2 * B z^2 := by rw [mul_pow,sq_abs]
  have hInt : IntegrableOn (fun z => (D₁ * |B z|)^2) S m := by
    simp_rw [he]
    exact hB.const_mul _
  have hpt (z : Ω) (hz : z ∈ S) (α : List κ) (ha : α.length ≤ N) :
      ‖mixed e α (join Q₁ f) (X s z)‖ ≤ D₁ * |B z| := by
    obtain ⟨i,hx,hq,hφ,hd⟩ := select z hz
    rw [← hx,← hq,← hφ]
    exact (point i α ha).trans (mul_le_mul_of_nonneg_left hd hD)
  refine (entry_density (B := fun z => D₁ * |B z|) hu hf hX hS hInt hpt).trans_eq ?_
  simp_rw [he]
  rw [integral_const_mul,mul_assoc]

end RegularPair

end
end Cusp.Entry

/-!
# An energy using only physical space derivatives

The density is computed in physical coordinates at a single position
before either field is subtracted. Its integral here still uses the
label measure. No change of measure is hidden in the estimate.
-/
namespace Cusp.Entry
open FromGraph Frame Set Chain StripNorm
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open MeasureTheory
variable {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {δ : I → ℝ} {K N : ℕ}
  {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}


def spatialDensity (e : κ → D) (t : κ) (N : ℕ) (U V : D → E) (w : D) : ℝ :=
  ∑ α ∈ Cell.spatialWords t (N+1), ‖mixed e α U w - mixed e α V w‖ ^ 2

theorem spatialDensity_nonneg (e : κ → D) (t : κ) (N : ℕ) (U V : D → E) (w : D) :
    0 ≤ spatialDensity e t N U V w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace RegularPair
variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
include w

theorem spatial (low : ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ i,
    ‖mixed e α (u i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (ref : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
    ‖mixed e α (v i) (graphMap e a l (φ i) (x i))‖ ≤ w.L) :
    SpatialInput e t a l x (fun i =>
      Real.sqrt (spatialDensity e t N (u i) (v i) (graphMap e a l (φ i) (x i)))) K N u v φ := by
  intro α ha ht
  refine ⟨max 1 w.L,zero_le_one.trans (le_max_left _ _),?_⟩
  intro i
  refine ⟨(ref α ha ht i).trans (le_max_right _ _),
    fun hk => (low α hk ht i).trans (le_max_right _ _),?_⟩
  let z := graphMap e a l (φ i) (x i)
  let f := fun β => ‖mixed e β (u i) z - mixed e β (v i) z‖ ^ 2
  have hα : α ∈ Cell.spatialWords t (N+1) := Cell.mem_spatialWords.mpr ⟨ha,ht⟩
  have hs : f α ≤ spatialDensity e t N (u i) (v i) z :=
    Finset.single_le_sum (f := f) (fun _ _ => sq_nonneg _) hα
  refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le hs

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

set_option maxHeartbeats 1600000 in
theorem spatial_energy
    (low : ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ i,
      ‖mixed e α (u i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (ref : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
      ‖mixed e α (v i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (m : Measure Ω) [IsFiniteMeasure m] (X : ℝ → Ω → D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (S : Set Ω)
      (U V : D → E) (Φ Ψ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
      Continuous (X s) → MeasurableSet S → S.Nonempty →
      (∀ z ∈ S, ∃ i, x i = X s z ∧ u i = U ∧ v i = V ∧ φ i = Φ ∧ ψ i = Ψ ∧
        q i = Q₁ ∧ r i = Q₀) →
      (∫ z in S, plain N e X (fun _ => Q₁-Q₀) (fun _ => Φ-Ψ) s z ∂m) ≤
        C * ∫ z in S, spatialDensity e t N U V (graphMap e a l Φ (X s z)) ∂m := by
  obtain ⟨C,hC,ctrl⟩ := w.energy (w.spatial low ref) m X
  refine ⟨C,hC,?_⟩
  rintro s S U V Φ Ψ Q₁ Q₀ hX hS ⟨z₀,hz⟩ cover
  obtain ⟨i,_,rfl,rfl,rfl,rfl,rfl,rfl⟩ := cover z₀ hz
  let p := fun z => graphMap e a l (φ i) (X s z)
  let D₀ := fun z => spatialDensity e t N (u i) (v i) (p z)
  have hp : Continuous p :=
    hX.add ((((w.hφ i).continuous.comp hX).sub (l.continuous.comp hX)).smul continuous_const)
  have hd : Continuous D₀ := continuous_finset_sum _ (fun α _ =>
    ((((Composition.smooth e α (w.hu i)).continuous.comp hp).sub
      ((Composition.smooth e α (w.hv i)).continuous.comp hp)).norm.pow 2))
  have eq : (fun z => (Real.sqrt (D₀ z))^2) = D₀ :=
    funext fun _ => Real.sq_sqrt (spatialDensity_nonneg _ _ _ _ _ _)
  have int : IntegrableOn (fun z => (Real.sqrt (D₀ z))^2) S m := by
    rw [eq]
    exact (Cusp.Spatial.integrable_slice m hd).integrableOn
  have bound := ctrl s S (fun z => Real.sqrt (D₀ z)) (q i-r i) (φ i-ψ i) hX hS int
    ((w.hq i).sub (w.hr i)) ((w.hφ i).sub (w.hψ i)) (by
      intro z hz'
      obtain ⟨j,hx,hu,hv,hφ,hψ,hq,hr⟩ := cover z hz'
      refine ⟨j,hx,by rw [hq,hr],by rw [hφ,hψ],?_⟩
      rw [hx,hu,hv,hφ])
  rw [eq] at bound
  exact bound

end RegularPair

end
end Cusp.Entry
