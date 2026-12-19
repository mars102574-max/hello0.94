import Direct300.Schedule

namespace Direct300.S8154

def slice : Slice := ⟨28107218625, 28110510985, 94931937788, 94943581738, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205773 := by decide +kernel

def plan : Schedule 28107218625 28110510985 94931937788 94943581738 :=
  .leaf slice bounds.1

end Direct300.S8154
