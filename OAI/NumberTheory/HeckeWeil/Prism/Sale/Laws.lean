/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Mount
public import OAI.NumberTheory.HeckeWeil.T.Width.Hub
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

public section

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T

variable {K : Type} [Field K] {T : Tariff K} (P : Price Site T)

lemma score_mul (F G : Feat K) [Finite F.X] [Finite G.X] :
    (F * G).score P = F.score P + G.score P :=
  P.score_tmul F.hs G.hs F.val G.val

lemma sale_mul (F G : Feat K) : sale P (F * G) = sale P F + sale P G := by
  apply le_antisymm
  · apply iSup_le; intro u
    obtain ⟨s, hs⟩ := F.exists_box (Set.finite_range (fun x : u.val => x.1.1))
    obtain ⟨t, ht⟩ := G.exists_box (Set.finite_range (fun x : u.val => x.1.2))
    refine le_trans ?_ (add_le_add (score_fin_le P F s) (score_fin_le P G t))
    rw [← costEmb_add, ← score_mul]
    refine costEmb_mono (score_mounted P (f := fun x =>
      (⟨_, hs ⟨x, rfl⟩⟩, ⟨_, ht ⟨x, rfl⟩⟩)) ?_)
    exact ⟨fun _ _ _ => Iff.rfl, fun y _ h =>
      ⟨⟨(y.1.1, y.2.1), u.2 _ fun a => let ⟨x, e⟩ := h a; ⟨_, x.2, e⟩⟩, rfl⟩,
      fun _ => rfl, fun _ _ => rfl⟩
  · rw [sale_eq P F, iSup_add_ereal]
    refine iSup_le fun s => ?_
    rw [add_comm, sale_eq P G, iSup_add_ereal]
    refine iSup_le fun t => ?_
    rw [add_comm, ← costEmb_add, ← score_mul]
    refine lift_mounted P (f := fun x => (x.1.1, x.2.1)) ?_
    exact ⟨fun _ _ _ => Iff.rfl, fun y _ h => ⟨(
      ⟨y.1, s.2 _ fun a => let ⟨x, e⟩ := h a; ⟨_, x.1.2, e.1⟩⟩,
      ⟨y.2, t.2 _ fun a => let ⟨x, e⟩ := h a; ⟨_, x.2.2, e.2⟩⟩), rfl⟩,
      fun _ => rfl, fun _ _ => rfl⟩

lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.sale_congr {F G : Feat K} (f : F.X → G.X) (surj : Function.Surjective f)
    (rel : ∀ a i j, F.v.rel a i j ↔ G.v.rel a (f i) (f j))
    (s : ∀ i, F.s i = G.s (f i)) (val : ∀ i, F.val i = G.val (f i)) :
    sale P F = sale P G :=
  sale_match P id f ⟨rel, fun x _ => ⟨x, rfl⟩, fun x _ => surj x, val, fun i _ => s i⟩

lemma sale_prod {I : Type} [i : Fintype I] (F : I → Feat K) :
    sale P (Feature.prod F) = ∑ i, sale P (F i) := by
  revert F
  refine @Fintype.induction_empty_option
    (fun J [Fintype J] => ∀ F : J → Feat K, sale P (Feature.prod F) = ∑ j, sale P (F j))
    ?_ ?_ ?_ I i
  · intro α β _ e h F
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← h (fun i => F (e i))]
    refine sale_congr P (fun x i => x (e i))
      ((e.symm.piCongrLeft' fun j => (F j).X).surjective) ?_ ?_ ?_
    · intro a x y
      exact e.symm.forall_congr_left
    · exact fun x => (e.sum_comp (fun i => (F i).s (x i))).symm
    · exact fun x => (e.prod_comp (fun i => (F i).val (x i))).symm
  · intro F
    rw [Fintype.sum_empty]
    rw [← sale_one P]
    refine sale_congr P (fun _ => ()) (fun _ => ⟨fun i => PEmpty.elim i, rfl⟩)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ i => PEmpty.elim i⟩) ?_ ?_
    · intro i; exact Fintype.sum_empty (fun a => (F a).s (i a))
    · intro i; exact Fintype.prod_empty (fun a => (F a).val (i a))
  · intro α _ h F
    rw [Fintype.sum_option, ← h (fun i => F (some i)), ← sale_mul]
    refine sale_congr P (fun x => (x none, fun i => x (some i)))
      Equiv.piOptionEquivProd.surjective (fun _ _ _ => Option.forall) ?_ ?_
    · exact fun i => Fintype.sum_option (fun a => (F a).s (i a))
    · exact fun i => Fintype.prod_option (fun a => (F a).val (i a))

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof
