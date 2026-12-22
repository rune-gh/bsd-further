/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Joint
public import OAI.NumberTheory.HeckeWeil.T.Score.Transfer

/-!
# Identities and estimates for scored prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

namespace Price

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K}
  {X : Type} [Finite X] (P : Price E C)

alias score_eq_bot := sc_eq_bot
alias scoreReal_mk := coe_sc
alias score_joint := real_joint
alias score_transl := sc_transl
alias score_mv := sc_mv

lemma score_const_layout (L : Layout E X) (c : ℝ) (T : X → K) :
    P.score L.view (fun _ => c) T = P.val L T + ↑c := by
  rw [P.sc_const, P.rules.vval_view]; rfl

lemma score_atom (e : E) (s : X → ℝ) (T : X → K) :
    P.score (View.atom e X) s T = C.charge (C.Fs s T) := by
  rw [P.sc_atom, Tariff.marks]

lemma score_delta (V : View E X) (s : X → ℝ)
    (T : X → K) (x : X) (ht : ∀ y, y ≠ x → T y = 0) :
    P.score V s T = C.scalar (T x) + ↑(s x) := by
  conv_lhs => rw [show T = Pi.single x (T x) by ext y; by_cases e : y = x <;> simp [e, ht]]
  exact P.sc_single ..

lemma score_congr {Y : Type} [Finite Y] {V : View E X} {W : View E Y}
    (hV : V.Separates) (hW : W.Separates) {s} (_hs : V.Score s) {t} (_ht : W.Score t)
    {T : X → K} {U : Y → K} {Z : Type} (x : Z → X) (y : Z → Y)
    (rel : ∀ a i j, V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (coverL : ∀ i, T i ≠ 0 → i ∈ Set.range x)
    (coverR : ∀ i, U i ≠ 0 → i ∈ Set.range y)
    (score : ∀ i, s (x i) = t (y i)) (tensor : ∀ i, T (x i) = U (y i)) :
    P.score V s T = P.score W t U :=
  P.sc_match_sep hV hW x y rel coverL coverR score tensor

lemma score_face {V : View E X} {s} (hs : V.Score s)
    {T U : X → K} {w} (hw : V.Score w) (nn : ∀ x, T x ≠ 0 → 0 ≤ w x)
    (face : ∀ x, U x = if w x = 0 then T x else 0) :
    P.score V s U ≤ P.score V s T :=
  P.sc_face hs hw nn face

lemma score_box {V : View E X} {s : X → ℝ}
    (T : X → K) {B} (hb : Box V B) :
    P.score V s (B.indicator T) ≤ P.score V s T :=
  P.sc_box hb s T

lemma score_tmul {V : View E X} {s} (hs : V.Score s)
    {Y : Type} [Finite Y] {W : View E Y} {t} (ht : W.Score t)
    (T : X → K) (U : Y → K) :
    P.score (V.prod W) (fun i => s i.1 + t i.2) (tmul T U) =
    P.score V s T + P.score W t U :=
  P.sc_prod hs ht T U

lemma score_shift {V : View E X} {s} (hs : V.Score s)
    (c : ℝ) (T : X → K) :
    P.score V (fun x => s x + c) T = P.score V s T + ↑c :=
  P.sc_shift (hs.add (.const c)) hs T (fun _ _ => rfl)

lemma score_le {V : View E X} {s} (hs : V.Score s)
    {t} (ht : V.Score t) (T : X → K) {c : ℝ} (le : ∀ x, T x ≠ 0 → s x ≤ t x + c) :
    P.score V s T ≤ P.score V t T + ↑c :=
  P.sc_shift_le hs ht T le

lemma score_direct {V : View E X} {s} (hs : V.Score s)
    {I : Type} [Fintype I] {u : Finset E} (hu : u.Nonempty) (supp : V.supp ⊆ (u : Set E))
    (T : I → X → K)
    (h : ∀ a ∈ u, ∀ i j x y, V.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j) :
    P.score V s (∑ i, T i) = soft (width u + C.c) (fun i => P.score V s (T i)) :=
  P.sc_direct hu supp hs h

lemma score_sum_le {V : View E X} {s} (hs : V.Score s)
    {I : Type} [Fintype I] {u : Finset E} (hu : u.Nonempty) (supp : V.supp ⊆ (u : Set E))
    (T : I → X → K) :
    P.score V s (∑ i, T i) ≤
    soft (width u + C.c) (fun i => P.score V s (T i)) +
      ↑(u.card * C.c * Real.log (Nat.card I)) :=
  P.sc_sum_le hu supp hs T

lemma score_ghz {u : Finset E} (hu : u.Nonempty) (s : X → ℝ) (T : X → K) :
    letI := Fintype.ofFinite X
    P.score (View.copies u id) s T =
    soft (width u + C.c) (fun x => C.scalar (T x) + ↑(s x)) := by
  let := Fintype.ofFinite X
  exact P.ghz_score hu s T

lemma score_move {S : Type} {V : View S X}
    {s} (hs : V.Score s) (f g : S → E) (T : X → K) :
    P.score (V.map g) s T ≤ P.score (V.map f) s T +
    ↑(∑ᶠ a, dist (f a) (g a) * Real.log (Nat.card (Quotient (V.setoid a)))) := by
  rw [freight_fin]
  exact P.sc_move _ hs f g T

end Price

end OAI.NumberTheory.HeckeWeil.T
