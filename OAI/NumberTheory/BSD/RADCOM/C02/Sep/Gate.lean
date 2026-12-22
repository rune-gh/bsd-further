/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Board

/-!
# Two opposite switches

Route a pair of labels through a common intermediate pair of sites.
The board costs at most the sum of the charges of the two ends.
Projecting to the crossed pair yields a lower bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Real
open scoped Classical Pointwise

variable (f : Fare) (R : Type) [Fintype R]

open OAI.NumberTheory.Transcendence.Tensor

abbrev Pin (R : Type) := Bool × R × R

def first {R : Type} (p : Pin R) := if p.1 then p.2.2 else p.2.1
def last {R : Type} (p : Pin R) := if p.1 then p.2.1 else p.2.2

def gate (a b u v : Site) : View Site (Pin R) :=
  View.copy a (fun p => (p.1, p.2.1)) ⊔ View.copy b (fun p => p.2.2) ⊔
    View.copy u first ⊔ View.copy v last

def toll (a b u v : Site) (x : Bool → ℝ) :=
  f.price.score (gate R a b u v) (fun p => x p.1) (fun _ => 1)

variable {a b c d u v : Site}

omit [Fintype R] in
lemma gate_mark (x : Bool → ℝ) :
    (gate R a b u v).Score (fun p => x p.1) :=
  .site a fun _ _ h => congrArg x ((Prod.mk.inj (h.1.1.1 rfl)).1)

def plug {R : Type} (p : Bool × Bool × R × R) : Pin R × Pin R :=
  ((p.1, p.2.2), (p.2.1, if p.1 = p.2.1 then p.2.2.1 else p.2.2.2,
    if p.1 = p.2.1 then p.2.2.2 else p.2.2.1))

omit [Fintype R] in
lemma fits (p : Pin R × Pin R) :
    p ∈ Set.range plug ↔ first p.1 = first p.2 ∧ last p.1 = last p.2 := by
  rcases p with ⟨⟨x, i, j⟩, y, k, l⟩
  constructor
  · rintro ⟨⟨x', y', i', j'⟩, h⟩
    simp [plug] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    cases x' <;> cases y' <;> simp [first, last]
  · intro h
    refine ⟨(x, y, i, j), ?_⟩
    cases x <;> cases y <;> simp [first, last, plug] at h ⊢ <;> grind

/-- Join the two gates at their output ports by testing equality at each port
and forgetting both internal labels. -/
lemma glue (J : ℝ) (u v : Site) (x y : Bool → ℝ) :
    f.boardPrice R J x y ≤ f.toll R (cloud 1 0) (cloud 1 f.z) u v x +
      f.toll R (hub J) (hub J + cloud 1 f.z) u v y := by
  let V := (gate R (cloud 1 0) (cloud 1 f.z) u v).prod
    (gate R (hub J) (hub J + cloud 1 f.z) u v)
  let s (p : Pin R × Pin R) := x p.1.1 + y p.2.1
  have hs : V.Score s := (gate_mark R x).prod (gate_mark R y)
  have he : f.board R J ≤ V.comap plug := by
    intro w p q h
    simp only [board, View.rel_sup, View.rel_copies, Finset.mem_singleton]
    exact ⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.2.1.1.1⟩, h.2.1.1.2⟩
  have hb : Box V (Set.range plug) := by
    intro p hp
    obtain ⟨q, hq, h⟩ := hp u
    obtain ⟨r, hr, k⟩ := hp v
    exact (fits R p).mpr ⟨(h.1.1.2 rfl).trans (((fits R q).mp hq).1.trans (h.2.1.2 rfl).symm),
      (k.1.2 rfl).trans (((fits R r).mp hr).2.trans (k.2.2 rfl).symm)⟩
  have drop := (f.price.flux_ultra not_false he).score
    (hs.comap plug le_rfl) (fun _ => 1)
  rw [WithBot.coe_zero, add_zero] at drop
  unfold toll
  rw [← Price.sc_prod _ (gate_mark R x) (gate_mark R y)]
  refine drop.trans (le_trans ?_ (f.price.sc_box hb s _))
  apply le_of_eq
  refine f.price.sc_embed plug ?_ (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) ?_ ?_
  · rintro ⟨i, j, k, l⟩ ⟨i', j', k', l'⟩ h
    simp [plug] at h ⊢
    tauto
  · intro p
    rw [Set.indicator_of_mem (Set.mem_range_self _)]
    simp [tmul]
  · intro p hp
    by_contra hn
    exact hp (Set.indicator_of_notMem (show p ∉ Set.range plug from hn) _)

lemma extend (a b u v u' v' : Site) (x : Bool → ℝ) :
    f.toll R a b u' v' x ≤ f.toll R a b u v x +
      ↑((dist u u' + dist v v') * log (Nat.card R) : ℝ) := by
  rw [add_mul]
  exact (((f.price.flux_copy (first (R := R)) u u').sup_left _).sup
    (f.price.flux_copy last v v')).score (gate_mark R x) _

variable [Nonempty R]

private def link (a b : Site) := View.copies {a, b} (id : R → R)

private lemma single_price (a b : Site) (s : ℝ) :
    f.price.score (link R a b) (fun _ => s) (fun _ => 1) =
      ↑(s + dist a b * log (Nat.card R) : ℝ) := by
  rw [link, Price.score_ghz _ (by simp)]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const,
    width_pair, ← Nat.card_eq_fintype_card]

private lemma pair_price {X : Type} [Finite X] {V : View Site X} {s : X → ℝ} {T : X → ℚ}
    (i : R × R → X) (hi : Function.Injective i) (a b u v : Site) (t : ℝ)
    (rel : ∀ w p q, V.rel w (i p) (i q) ↔
      ((w = a ∨ w = u → p.1 = q.1) ∧ (w = b ∨ w = v → p.2 = q.2)))
    (hs : ∀ p, s (i p) = t) (ones : ∀ p, T (i p) = 1)
    (cov : ∀ p, T p ≠ 0 → p ∈ Set.range i) :
    f.price.score V s T = ↑(t + (dist a u + dist b v) * log (Nat.card R) : ℝ) := by
  have mark (a b : Site) (c : ℝ) : (link R a b).Score (fun _ => c) :=
    .site a fun _ _ _ => rfl
  have h := f.price.sc_prod (mark a u t) (mark b v 0) (fun _ => 1) (fun _ => 1)
  rw [single_price, single_price, ← WithBot.coe_add, zero_add,
    add_assoc t, ← add_mul] at h
  refine Eq.trans (Eq.symm ?_) h
  refine f.price.sc_embed i hi ?_ (fun p _ => by simp [hs]) (fun p => by simp [ones, tmul]) cov
  intro w p q
  simp [rel, link]

private def part (e : Bool) (p : Pin R) : ℚ := if p.1 = e then 1 else 0

private lemma part_price (a b u v : Site) (x : Bool → ℝ) (e : Bool) :
    f.price.score (gate R a b u v) (fun p => x p.1) (part R e) =
      ↑(x e + (dist a (if e then v else u) + dist b (if e then u else v)) *
        log (Nat.card R) : ℝ) := by
  refine f.pair_price R (fun p => (e, p)) (fun _ _ h => (Prod.mk.inj h).2)
    _ _ _ _ _ ?_ (fun _ => rfl) (by simp [part]) ?_
  · intro w p q
    cases e <;> simp [gate, first, last] <;> tauto
  · rintro ⟨i, p⟩ h
    simp [part] at h
    exact ⟨p, by rw [h]⟩

lemma lower (J s t : ℝ) :
    ↑((dist (cloud 1 0) (hub J + cloud 1 f.z) + dist (cloud 1 f.z) (hub J)) *
      log (Nat.card R) : ℝ) ≤ f.boardPrice R J (penalty s) (penalty t ∘ not) := by
  let B : Set (Bool × Bool × R × R) := {p | p.1 = false ∧ p.2.1 = true}
  have hb : Box (f.board R J) B := by
    intro p hp
    obtain ⟨q, hq, h⟩ := hp (cloud 1 0)
    obtain ⟨r, hr, k⟩ := hp (hub J)
    exact ⟨(Prod.mk.inj (h.1.1.1 (by simp))).1.trans hq.1,
      (Prod.mk.inj (k.1.2 (by simp))).1.trans hr.2⟩
  refine le_trans ?_ (f.price.sc_box hb _ _)
  rw [f.pair_price R (fun p => (false, true, p)) (by simp [Function.Injective])
    (cloud 1 0) (cloud 1 f.z) (hub J + cloud 1 f.z) (hub J) 0, zero_add]
  · intro w p q
    simp [board]
    tauto
  · simp [penalty]
  · simp [B]
  · rintro ⟨i, j, p⟩ h
    simp [B, Set.indicator] at h
    exact ⟨p, by rw [h.1, h.2]⟩

lemma gate_upper (a b u v : Site) (x : Bool → ℝ) :
    f.toll R a b u v x ≤ soft (width {a, b, u, v}) fun e : Bool =>
      ↑(x e + (dist a (if e then v else u) + dist b (if e then u else v)) *
        log (Nat.card R) : ℝ) := by
  have supp : (gate R a b u v).supp ⊆ (↑({a, b, u, v} : Finset Site) : Set Site) := by
    rintro w ⟨p, q, h⟩
    by_contra hn
    simp at hn
    exact h (by simp [gate, hn])
  have h := f.price.score_sum_le (gate_mark R x)
    (Finset.insert_nonempty _ _) supp (part R)
  have he : ∑ i, part R i = fun _ => 1 := by
    funext p
    cases e : p.1 <;> simp [part, e]
  rw [he, Tariff.cold_c, add_zero, mul_zero, zero_mul, WithBot.coe_zero, add_zero] at h
  simp_rw [part_price] at h
  exact h

lemma rect_width (a u z : Site) :
    width {a, a + z, u, u + z} = dist a u + ‖z‖ := by
  have he : ({a, a + z, u, u + z} : Finset Site) = ({a, u} : Finset Site) + {0, z} := by
    ext x
    simp [Finset.mem_add, or_and_right, and_or_left, exists_or]
    grind
  rw [he, Width.add (by simp) (by simp), width_pair, width_pair, dist_zero_left]

lemma diag_dist (a b : ℝ) :
    dist (hub a) (hub b + cloud 1 f.z) = √((a - b) ^ 2 + f.h ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [hub, cloud, h, Real.dist_eq]

lemma board_width {J : ℝ} (hJ : 0 ≤ J) :
    width {cloud 1 0, cloud 1 f.z, hub J, hub J + cloud 1 f.z} = J + f.h := by
  have hz : cloud 1 0 = 0 := by simp [cloud]
  rw [hz]
  simpa [hub, cloud, h, abs_of_nonneg hJ] using rect_width 0 (hub J) (cloud 1 f.z)

lemma board_lower {L : ℝ} (he : log (Fintype.card R) = L) (J s t : ℝ) :
    ↑(2 * √(J ^ 2 + f.h ^ 2) * L : ℝ) ≤
      f.boardPrice R J (penalty s) (penalty t ∘ not) := by
  have e : hub 0 = 0 := by simp [hub]
  have z : cloud 1 0 = hub 0 := by simp [hub, cloud]
  have h := f.diag_dist J 0
  rw [e, zero_add, sub_zero, dist_comm] at h
  simpa only [z, h, diag_dist, zero_sub, neg_sq, ← two_mul, Nat.card_eq_fintype_card, he]
    using f.lower R J s t

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
