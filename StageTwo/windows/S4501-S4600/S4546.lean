import Direct300.Schedule

namespace Direct300.S4546

def slice : Slice := ⟨16091506067, 16094883182, 52920568333, 52932212284, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211070 := by decide +kernel

def plan : Schedule 16091506067 16094883182 52920568333 52932212284 :=
  .leaf slice bounds.1

end Direct300.S4546
