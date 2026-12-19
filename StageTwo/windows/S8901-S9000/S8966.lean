import Direct300.Schedule

namespace Direct300.S8966

def slice : Slice := ⟨30775096320, 30778375300, 104386824705, 104398468654, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204937 := by decide +kernel

def plan : Schedule 30775096320 30778375300 104386824705 104398468654 :=
  .leaf slice bounds.1

end Direct300.S8966
