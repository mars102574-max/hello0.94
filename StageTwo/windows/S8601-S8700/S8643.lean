import Direct300.Schedule

namespace Direct300.S8643

def slice : Slice := ⟨29715155542, 29718439681, 100625829046, 100637472997, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205259 := by decide +kernel

def plan : Schedule 29715155542 29718439681 100625829046 100637472997 :=
  .leaf slice bounds.1

end Direct300.S8643
