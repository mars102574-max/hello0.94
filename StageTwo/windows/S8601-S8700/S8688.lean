import Direct300.Schedule

namespace Direct300.S8688

def slice : Slice := ⟨29862925687, 29866209095, 101149806770, 101161450720, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205213 := by decide +kernel

def plan : Schedule 29862925687 29866209095 101149806770 101161450720 :=
  .leaf slice bounds.1

end Direct300.S8688
