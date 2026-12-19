import Buthe.StageTwo.Batch

namespace Buthe.StageTwo.WindowCertificate

inductive HeightKey where
  | fixed (heightQ80 : Nat)
  | gram (index : Nat)
  deriving DecidableEq, Repr

structure Boundary where
  id : Nat
  key : HeightKey
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Boundary.formatOK (b : Boundary) : Bool :=
  match b.key with
  | .fixed height => decide (b.lo = height ∧ b.hi = height)
  | .gram _ => decide (b.lo ≤ b.hi)

structure Window where
  id : Nat
  left : Boundary
  right : Boundary
  deriving DecidableEq, Repr

def Window.formatOK (w : Window) : Bool :=
  w.left.formatOK && w.right.formatOK &&
    decide (w.id = w.left.id+1 ∧ w.id = w.right.id ∧ w.left.hi < w.right.lo)

def follows (left : Boundary) : List Window → Bool
  | [] => true
  | w :: ws => decide (w.left = left) && w.formatOK && follows w.right ws

def lastBoundary (left : Boundary) : List Window → Boundary
  | [] => left
  | w :: ws => lastBoundary w.right ws

def sumCounts (count : Window → Nat) : List Window → Nat
  | [] => 0
  | w :: ws => count w + sumCounts count ws

structure Table where
  window : Window
  boxes : List Bracket

inductive InputStatus where
  | awaitingTable
  | invalid
  | awaitingAnalyticEvidence
  deriving Repr, DecidableEq

structure Slot where
  window : Window
  data : Option Table

def inspect (w : Window) : Option Table → InputStatus
  | none => .awaitingTable
  | some t =>
    if w.formatOK && decide (t.window = w) && checkBrackets w.left.hi w.right.lo t.boxes then
      .awaitingAnalyticEvidence
    else .invalid

def Slot.status (s : Slot) : InputStatus := inspect s.window s.data

structure AcceptedInput (w : Window) (t : Table) : Prop where
  formatOK : w.formatOK = true
  windowMatch : t.window = w
  geometry : checkBrackets w.left.hi w.right.lo t.boxes = true

private theorem and_parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem inspected_input {w : Window} {data : Option Table}
    (checked : inspect w data = .awaitingAnalyticEvidence) :
    ∃ t, data = some t ∧ AcceptedInput w t := by
  cases data with
  | none => cases checked
  | some t =>
    change (if (w.formatOK && decide (t.window = w) &&
      checkBrackets w.left.hi w.right.lo t.boxes) = true then
      InputStatus.awaitingAnalyticEvidence else .invalid) = .awaitingAnalyticEvidence at checked
    split at checked
    · next h =>
      obtain ⟨left,geometry⟩ := and_parts h
      obtain ⟨fmt,bound⟩ := and_parts left
      exact ⟨t,rfl,fmt,of_decide_eq_true bound,geometry⟩
    · cases checked

structure Evidence {Point : Type u} (height : Point → Ordinate) (onLine : Point → Prop)
    (atOrBelow : HeightKey → Point → Bool) (population : List Point) (w : Window) (t : Table) : Prop where
  input : AcceptedInput w t
  nested : ∀ z ∈ population, atOrBelow w.left.key z = true → atOrBelow w.right.key z = true
  counts : ∃ lower : Nat, lower ≤ (population.filter (atOrBelow w.left.key)).length ∧
    (population.filter (atOrBelow w.right.key)).length ≤ lower + t.boxes.length
  crossings : ∀ b ∈ t.boxes, ∃ z, z ∈ inWindow (atOrBelow w.left.key) (atOrBelow w.right.key) population ∧
    Ordinate.inside b (height z) ∧ onLine z

theorem assemble {Point : Type u} {height : Point → Ordinate} {onLine : Point → Prop}
    {atOrBelow : HeightKey → Point → Bool} {population : List Point} {w : Window} {t : Table}
    (ev : Evidence height onLine atOrBelow population w t) :
    Isolated (fun b z => Ordinate.inside b (height z)) onLine t.boxes
      (inWindow (atOrBelow w.left.key) (atOrBelow w.right.key) population) := by
  obtain ⟨lower,left,right⟩ := ev.counts
  exact certify_window_from_prefixes height onLine _ _ population t.boxes w.left.hi w.right.lo
    lower ev.nested ev.input.geometry left right ev.crossings

def HasEvidence {Point : Type u} (height : Point → Ordinate) (onLine : Point → Prop)
    (atOrBelow : HeightKey → Point → Bool) (population : List Point)
    (w : Window) (data : Option Table) : Prop :=
  ∃ t, data = some t ∧ Evidence height onLine atOrBelow population w t

theorem missing_unprovable {Point : Type u} (height : Point → Ordinate) (onLine : Point → Prop)
    (atOrBelow : HeightKey → Point → Bool) (population : List Point) (w : Window) :
    ¬ HasEvidence height onLine atOrBelow population w none := by
  intro h
  obtain ⟨_,eq,_⟩ := h
  cases eq

theorem all_missing_unprovable {Point : Type u} (height : Point → Ordinate) (onLine : Point → Prop)
    (atOrBelow : HeightKey → Point → Bool) (population : List Point) (slots : List Slot)
    (absent : slots.all (fun s => s.data.isNone) = true) :
    ∀ s ∈ slots, ¬ HasEvidence height onLine atOrBelow population s.window s.data := by
  induction slots with
  | nil => intro _ h; cases h
  | cons s ss ih =>
    obtain ⟨head,tail⟩ := and_parts absent
    change s.data.isNone = true at head
    intro item hm
    cases hm with
    | head =>
      cases eq : s.data with
      | none => exact missing_unprovable height onLine atOrBelow population s.window
      | some t => rw [eq] at head; cases head
    | tail _ h => exact ih tail _ h

theorem empty_requires_zero_count {Point : Type u} {height : Point → Ordinate}
    {onLine : Point → Prop} {atOrBelow : HeightKey → Point → Bool} {population : List Point}
    {w : Window} {t : Table} (ev : Evidence height onLine atOrBelow population w t)
    (empty : t.boxes = []) :
    (inWindow (atOrBelow w.left.key) (atOrBelow w.right.key) population).length = 0 :=
  (assemble ev).count.trans (congrArg List.length empty)

private theorem chain_count (prefixCount : HeightKey → Nat) (count : Window → Nat)
    (left : Boundary) (windows : List Window) (chain : follows left windows = true)
    (step : ∀ w ∈ windows, prefixCount w.left.key + count w = prefixCount w.right.key) :
    prefixCount left.key + sumCounts count windows = prefixCount (lastBoundary left windows).key := by
  induction windows generalizing left with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨both,tail⟩ := and_parts chain
    have common : w.left = left := of_decide_eq_true (and_parts both).1
    change prefixCount left.key + (count w + sumCounts count ws) = _
    rw [←common,←Nat.add_assoc,step w (.head _)]
    exact ih w.right tail (fun v hv => step v (.tail _ hv))

theorem assemble_chain {Point : Type u} {height : Point → Ordinate} {onLine : Point → Prop}
    {atOrBelow : HeightKey → Point → Bool} {population : List Point}
    {left : Boundary} {windows : List Window} (table : Window → Table)
    (chain : follows left windows = true)
    (evidence : ∀ w ∈ windows, Evidence height onLine atOrBelow population w (table w)) :
    (population.filter (atOrBelow left.key)).length +
      sumCounts (fun w => (table w).boxes.length) windows =
      (population.filter (atOrBelow (lastBoundary left windows).key)).length := by
  apply chain_count (fun key => (population.filter (atOrBelow key)).length) _ left windows chain
  intro w hw
  have e := evidence w hw
  rw [←(assemble e).count]
  exact prefix_add_window _ _ population e.nested

theorem covers_every_root {Point : Type u} {height : Point → Ordinate} {onLine : Point → Prop}
    {atOrBelow : HeightKey → Point → Bool} {population : List Point} {w : Window}
    {t : Table} (ev : Evidence height onLine atOrBelow population w t) (rootInWindow : Point → Prop)
    (complete : ∀ z, rootInWindow z → z ∈ inWindow (atOrBelow w.left.key) (atOrBelow w.right.key) population) :
    ∀ z, rootInWindow z → onLine z ∧ ∃ box ∈ t.boxes, Ordinate.inside box (height z) :=
  fun z hz => (assemble ev).covers z (complete z hz)

end Buthe.StageTwo.WindowCertificate
