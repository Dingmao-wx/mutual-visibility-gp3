import Std.Tactic

namespace MutualVisibility.Neighborhood

def pack : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => 2 * pack n (fun i => f i.succ) + (f 0).toNat

theorem pack_bound (n : Nat) (f : Fin n → Bool) : pack n f < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun i => f i.succ)
    simp only [pack, Nat.pow_succ]
    cases f 0 <;> simp <;> omega

theorem testBit_pack (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (pack n f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [pack, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp <;> omega
    · change (pack (n+1) f).testBit (j.val+1) = f j.succ
      rw [Nat.testBit_add_one, pack]
      have eq : (2 * pack n (fun i => f i.succ) + (f 0).toNat) / 2 =
          pack n (fun i => f i.succ) := by
        cases f 0 <;> simp <;> omega
      rw [eq]
      exact ih (fun i => f i.succ) j

abbrev Index := Fin 7

def slot (a b : Index) : Fin 21 :=
  ⟨(b.val * (b.val - 1) / 2 + a.val) % 21, Nat.mod_lt _ (by decide)⟩

theorem slot_injective_on_ordered :
    ∀ a b c d : Index, a < b → c < d → slot a b = slot c d → a = c ∧ b = d := by
  decide

def bit (mask : Nat) (a b : Index) : Bool := mask.testBit (slot a b).val

def wedge (mask : Nat) (a b c : Index) : Bool :=
  let x := bit mask a b
  let y := bit mask a c
  let z := bit mask b c
  (x && y) || (x && z) || (y && z)

def ids : List Index := List.ofFn id

def triples : List (Index × Index × Index) :=
  ids.flatMap fun a => (ids.filter (a < ·)).flatMap fun b =>
    (ids.filter (b < ·)).map fun c => (a,b,c)

def quadruples : List (Index × Index × Index × Index) :=
  ids.flatMap fun a => (ids.filter (a < ·)).flatMap fun b =>
    (ids.filter (b < ·)).flatMap fun c => (ids.filter (c < ·)).map fun d => (a,b,c,d)

def valid (mask : Nat) : Bool :=
  triples.all (fun (a,b,c) => !(bit mask a b && bit mask a c && bit mask b c)) &&
  quadruples.all (fun (a,b,c,d) =>
    wedge mask a b c || wedge mask a b d || wedge mask a c d || wedge mask b c d)

theorem masks_excluded : (List.range (2^21)).all (fun m => !(valid m)) = true := by
  native_decide

end MutualVisibility.Neighborhood
