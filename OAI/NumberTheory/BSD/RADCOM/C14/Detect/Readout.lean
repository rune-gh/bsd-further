/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh}

/-- Bill: cost plus error of cut X at target U. -/
def bill (v : W.Place) (h : ℝ) (A : W.C.Ob) (U X : W.G.Back.Cut) : ℝ :=
  W.cost A X + W.bmass.gap (v.bar h A X) (v.bar h A U)

/-- An echo at rate r. -/
def Echo (v : W.Place) (h : ℝ) (A : W.C.Ob) (U : W.G.Back.Cut) (r : ℝ) : Prop :=
  ∃ X, W.Regular A X ∧ 0 < len X ∧ bill v h A U X < r * len X

/-- A generic transfer test by jointly injective integral arrows. -/
def Sends (A : W.C.Ob) (U : W.G.Back.Cut)
    (B : W.C.Ob) (V : W.G.Back.Cut) : Prop :=
  ∀ X ≤ (W.H A).full, X ≠ ⊥ → ∃ f : W.C.Back.Arr, (f :ₒ A.back ⟶ B.back) ∧
    (W.Harr f).map U ≤ V ∧ (W.Harr f).map X ≠ ⊥

/-- Acoustic rules at a normal place and a positive duration h. -/
structure EchoRules (v : W.Place) (h : ℝ) : Prop where
  map {A U B V r} (x : W.BHost A U) (y : W.BHost B V) :
      Sends A U B V → Echo v h A U r → Echo v h B V r
  adjoin {A U B Y r s} (x : W.BHost A U) (y : W.Regular B Y) :
      Echo v h A U r → len Y = 1 → W.cost B Y < s → Echo v h (A*B) (U*Y) (r+s)
  cancel {A B V r} (a : W.Neutral A) (y : W.BHost B V) :
      Echo v h (A*B) ((W.H A).full*V) r → Echo v h B V r

  /-- Echo by projection. Project off L in the first register. A spec target
  C on both registers supports the desired target J modulo L; C large enough
  for reliable signal; L cheap, and C inexpensive to lift. -/
  project {A B L C J} (a : W.Register A) (b : W.Register B)
      (x : W.Regular A L) (c : W.BHost (A*B) C) (j : W.BHost B J)
      (supp : ((W.H A).proj L * (W.H B).id).map C ≤
        ((W.H A).quot L).full * J)
      {β δ τ : ℝ} (hd : 0 < δ)
      (tiny : τ < β/2) (tiny' : τ < δ*β/4)
      (gain : len L * W.r B + β * W.r (A*B) ≤ len C)
      (fee : W.fee h A L ≤ τ)
      (price : v.liftPrice h (A*B) (v.bar h (A*B) C) < τ) :
      Echo v h B J (δ*h)

/-! ## Readout -/

structure Lens (W : Coh) (G : Type) where
  /-- Register in which shift sensitization was measured. -/
  V : W.C.Ob
  /-- Measurement cells. -/
  patch : G → W.G.Back.Cut
  /-- Register in which we produce echo targets. -/
  Y : W.C.Ob
  /-- Test cells. -/
  jet : G → W.G.Back.Cut
  /-- Echo target pieces. -/
  pocket : G → W.G.Back.Cut

structure Motion (W : Coh) (G : Type) where
  B : W.C.Ob
  X : G → W.G.Back.Cut

variable {G I : Type} [AddCommGroup G] [Fintype I]
variable (L : Lens W G) (M : Motion W G)

structure Lens.Good (ray : I → ℤ) (w : ℝ) : Prop where
  fst : W.Register L.V
  snd : W.Register L.Y
  jet (g) : W.Regular L.Y (L.jet g)
  rank (g) : w * W.r L.Y ≤ len (L.jet g)
  pocket (g) : L.pocket g ≤ (W.H L.Y).full
  /-- Interpolation criterion. -/
  resolve (u t : G) :
    ∃ D s, ∃ (P : I → W.G.Back.Arr),
      (s :ₒ W.H L.Y ⟶ D) ∧
      s.ker ≤ L.pocket t ∧
      (∀ i, P i :ₒ (W.H L.V * W.H L.Y) ⟶ (W.H L.V * D)) ∧
      (W.H L.V * W.H L.Y).sumAll (W.H L.V * D) P = (W.H L.V).id * s ∧
      ∀ i g, (P i).map ((W.H L.V).full * L.jet g) ≤
        L.patch (u + ray i • (t+g)) * D.full

structure Motion.Good : Prop where
  register : W.Register M.B
  regular (g) : W.Regular M.B (M.X g)
  orbit (d : G) : ∃ f, (f :ₒ M.B.back ⟶ M.B.back) ∧ f.Iso ∧
    ∀ g, (W.Harr f).map (M.X g) = M.X (d+g)

structure Contrast (η : ℝ) (F : W.G.Back.Cut) : Prop where
  regular : W.Regular (M.B * L.V) F
  trace (g : G) : M.X g * L.patch g ≤ F
  visible : ∃ u, η * W.r (M.B * L.V) + len F ≤
    len (F ⊔ M.X u * (W.H L.V).full)

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
