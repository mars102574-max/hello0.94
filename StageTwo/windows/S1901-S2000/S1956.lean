import Direct300.Schedule

namespace Direct300.S1956

def slice : Slice := ⟨7200874534, 7204382124, 22760179418, 22771824427, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219225 := by decide +kernel

def plan : Schedule 7200874534 7204382124 22760179418 22771824427 :=
  .leaf slice bounds.1

end Direct300.S1956
