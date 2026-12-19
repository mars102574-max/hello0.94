import Direct300.Schedule

namespace Direct300.S8965

def slice : Slice := ⟨30771817324, 30775096320, 104375180755, 104386824705, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204938 := by decide +kernel

def plan : Schedule 30771817324 30775096320 104375180755 104386824705 :=
  .leaf slice bounds.1

end Direct300.S8965
