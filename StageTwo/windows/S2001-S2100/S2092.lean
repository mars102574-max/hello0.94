import Direct300.Schedule

namespace Direct300.S2092

def slice : Slice := ⟨7677173333, 7680670189, 24343900701, 24355545710, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218554 := by decide +kernel

def plan : Schedule 7677173333 7680670189 24343900701 24355545710 :=
  .leaf slice bounds.1

end Direct300.S2092
