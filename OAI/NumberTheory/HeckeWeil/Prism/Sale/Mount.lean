/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Basic
public import OAI.NumberTheory.HeckeWeil.T.Scored
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import OAI.NumberTheory.HeckeWeil.T.Score.Flux

public section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

instance {S A : Type} [One A] : Finite (1 : Feature S A).X := inferInstanceAs (Finite Unit)

instance {S A : Type} [Mul A] (F G : Feature S A) [Finite F.X] [Finite G.X] : Finite (F * G).X :=
  inferInstanceAs (Finite (F.X × G.X))

lemma iSup_add_ereal {ι : Sort*} (f : ι → EReal) (a : EReal) :
    (⨆ i, f i) + a = ⨆ i, (f i + a) := by
  refine le_antisymm ?_ (iSup_le fun i => add_le_add_left (le_iSup f i) _)
  by_cases h : a = ⊥; · simp [h]
  by_cases k : (⨆ i, (f i + a)) = ⊤; · rw [k]; exact le_top
  exact EReal.add_le_of_le_sub (iSup_le fun i =>
    (EReal.le_sub_iff_add_le (.inl h) (.inr k)).mpr (le_iSup (fun j => f j + a) i))

end OAI.NumberTheory.HeckeWeil.Prism

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T

variable {K : Type} [Field K] {T : Tariff K} (P : Price Site T)

lemma score_match {F G : Feat K} [Finite F.X] [Finite G.X]
    {I : Type} (f : I → F.X) (g : I → G.X) (h : MatchFeatures F G f g) :
    F.score P = G.score P := by
  refine P.score_congr F.sep G.sep F.hs G.hs
    (fun i : {i // F.val (f i) ≠ 0} => f i) (fun i => g i)
    (fun a i j => h.rel a i j) ?_ ?_ (fun i => h.s _ i.2) (fun i => h.val i)
  · intro x hx; obtain ⟨i, rfl⟩ := h.fst x hx; exact ⟨⟨i, hx⟩, rfl⟩
  · intro y hy; obtain ⟨i, rfl⟩ := h.snd y hy; exact ⟨⟨i, (h.val i).trans_ne hy⟩, rfl⟩

lemma score_mounted {G F : Feat K} [Finite G.X] [Finite F.X]
    {f : G.X → F.X} (h : Mounted G F f) :
    G.score P ≤ F.score P := by
  let u := hullBox F.v (Set.range f)
  suffices G.score P = (F.set (u.indicator F.val)).score P from
    this.trans_le (P.score_box _ (box_hullBox _ _))
  refine score_match P id f ⟨h.rel, fun x _ => ⟨x, rfl⟩, ?_, ?_, h.score⟩
  · intro x hx
    change u.indicator F.val x ≠ 0 at hx
    by_cases e : x ∈ u
    · rw [Set.indicator_of_mem e] at hx
      refine h.box x hx fun a => ?_
      obtain ⟨_, ⟨y, rfl⟩, eq⟩ := e a
      exact ⟨y, eq⟩
    · simp [e] at hx
  · intro i
    rw [← h.val]
    exact (Set.indicator_of_mem (subset_hullBox _ _ (Set.mem_range_self i)) F.val).symm

lemma sale_finite (F : Feat K) [Finite F.X] :
    sale P F = costEmb (F.score P) := by
  refine le_antisymm (iSup_le fun t => costEmb_mono (score_mounted P (mount_fin F t))) ?_
  obtain ⟨t, h⟩ := F.exists_box (Set.toFinite Set.univ)
  refine le_trans ?_ (score_fin_le P F t)
  rw [score_match P (G := F.fin t) id (fun x => ⟨x, h trivial⟩ : F.X → (F.fin t).X)]
  exact ⟨fun _ _ _ => Iff.rfl, fun i _ => ⟨i, rfl⟩, fun i _ => ⟨_, rfl⟩,
    fun _ => rfl, fun _ _ => rfl⟩

lemma lift_mounted {G F : Feat K} [Finite G.X] {f : G.X → F.X} (h : Mounted G F f) :
    costEmb (G.score P) ≤ sale P F := by
  obtain ⟨t, ht⟩ := F.exists_box (Set.finite_range f)
  exact (costEmb_mono (score_mounted P (h.factor t fun x => ht ⟨x, rfl⟩))).trans
    (score_fin_le P F t)

lemma sale_mounted {G F : Feat K} {f : G.X → F.X} (h : Mounted G F f) :
    sale P G ≤ sale P F :=
  iSup_le fun t => lift_mounted P ((mount_fin G t).trans h)

lemma sale_cut {F : Feat K} {t} (h : Box F.v t) : sale P (F.cut t) ≤ sale P F :=
  sale_mounted P (mount_cut F h)

private lemma sale_match_le {F G : Feat K} {I : Type} (f : I → F.X) (g : I → G.X)
    (h : MatchFeatures F G f g) : sale P F ≤ sale P G := by
  apply iSup_le; intro t
  let A := F.fin t
  let D := {x : A.X // A.val x ≠ 0}
  let H := A.comap (fun x : D => x.1) Subtype.val_injective
  have : Finite A.X := inferInstanceAs (Finite (F.fin t).X)
  have e (x : D) : ∃ i, f i = x.1.1 := h.fst _ x.2
  choose i hi using e
  have mnt : Mounted H G (g ∘ i) := by
    constructor
    · intro a x y
      rw [Function.comp_apply, Function.comp_apply, ← h.rel, hi, hi]
      rfl
    · intro y hn e
      obtain ⟨j, rfl⟩ := h.snd _ hn
      have mem := t.2 (f j) fun a => by
        obtain ⟨x, p⟩ := e a
        exact ⟨_, x.1.2, hi x ▸ (h.rel ..).mpr p⟩
      let x : D := ⟨⟨_, mem⟩, (h.val _).trans_ne hn⟩
      exact ⟨x, G.sep fun a => (h.rel ..).mp (by rw [hi])⟩
    · intro x; rw [Function.comp_apply, ← h.val, hi]; rfl
    · intro x _
      exact (congrArg F.s (hi x).symm).trans (h.s _ ((congrArg F.val (hi x)).trans_ne x.2))
  have eq : A.score P = H.score P := score_match P (fun x : D => x.1) id
    ⟨fun _ _ _ => Iff.rfl, fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun x _ => ⟨x, rfl⟩,
      fun _ => rfl, fun _ _ => rfl⟩
  exact (costEmb_mono eq.le).trans (lift_mounted P mnt)

lemma sale_match {F G : Feat K} {I : Type} (f : I → F.X) (g : I → G.X)
    (h : MatchFeatures F G f g) : sale P F = sale P G :=
  (sale_match_le P f g h).antisymm (sale_match_le P g f h.symm)

lemma sale_one : sale P 1 = 0 := by
  have e := P.score_delta (1 : Feat K).v (1 : Feat K).s (1 : Feat K).val ()
    fun _ h => (h rfl).elim
  rw [sale_finite, Feature.score, e]
  change costEmb (T.scalar 1 + (↑(0 : ℝ))) = 0
  simp

lemma sale_shift (F : Feat K) (c : ℝ) :
    sale P (F.shift c) = sale P F + c := by
  rw [sale_eq, sale_eq, iSup_add_ereal]
  refine iSup_congr fun t => ?_
  rw [← costEmb_coe, ← costEmb_add]
  exact congrArg _ (P.score_shift (F.fin t).hs c (F.fin t).val)

/-- Forget site information after restricting to a box of surviving inputs. -/
lemma sale_select [Quiet T] {F G : Feat K} (f : G.X → F.X)
    (send : ∀ ⦃a x y⦄, F.v.rel a (f x) (f y) → G.v.rel a x y)
    (box : ∀ x, F.val x ≠ 0 → (∀ a, ∃ y, F.v.rel a x (f y)) → x ∈ Set.range f)
    (val : ∀ x, F.val (f x) = G.val x)
    (s : ∀ x, F.val (f x) ≠ 0 → G.s x ≤ F.s (f x)) :
    sale P G ≤ sale P F := by
  have inj : Function.Injective f := fun _ _ e => G.sep fun a => send (by rw [e])
  let H := F.comap f inj
  have hm : Mounted H F f := ⟨fun _ _ _ => Iff.rfl, box, fun _ => rfl, fun _ _ => rfl⟩
  have hv : G.v ≤ H.v := fun _ _ _ h => send h
  refine iSup_le fun t => ?_
  let b : H.boxes := ⟨t.val, t.2.pull (f := id) hv⟩
  refine le_trans ?_ (lift_mounted P ((mount_fin H b).trans hm))
  have he : (G.fin t).val = (H.fin b).val := funext fun x => (val x.val).symm
  have ha : (G.fin t).v ≤ (H.fin b).v := fun _ _ _ h => send h
  refine costEmb_mono ?_
  rw [Feature.score, he]
  refine ((P.flux_ultra Quiet.ultra ha).score ((G.fin t).hs.mono ha) _).trans ?_
  rw [WithBot.coe_zero, add_zero]
  exact (P.score_le ((G.fin t).hs.mono ha) (H.fin b).hs _
    (c := 0) fun x hx => (s x.val hx).trans (add_zero _).ge).trans (add_zero _).le

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof
