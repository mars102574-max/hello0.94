import Direct300.Schedule

namespace Direct300.S1957

def slice : Slice := ⟨7204382124, 7207889632, 22771824427, 22783469436, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219220 := by decide +kernel

def plan : Schedule 7204382124 7207889632 22771824427 22783469436 :=
  .leaf slice bounds.1

end Direct300.S1957
