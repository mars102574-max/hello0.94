import Direct300.Schedule

namespace Direct300.S4545

def slice : Slice := ⟨16088128919, 16091506067, 52908924382, 52920568333, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211072 := by decide +kernel

def plan : Schedule 16088128919 16091506067 52908924382 52920568333 :=
  .leaf slice bounds.1

end Direct300.S4545
