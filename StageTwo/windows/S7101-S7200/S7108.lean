import Direct300.Schedule

namespace Direct300.S7108

def slice : Slice := ⟨24653434588, 24656746487, 82752366711, 82764010659, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206994 := by decide +kernel

def plan : Schedule 24653434588 24656746487 82752366711 82764010659 :=
  .leaf slice bounds.1

end Direct300.S7108
