import Direct300.Schedule

namespace Direct300.S8665

def slice : Slice := ⟨29787402835, 29790686616, 100881995935, 100893639885, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205237 := by decide +kernel

def plan : Schedule 29787402835 29790686616 100881995935 100893639885 :=
  .leaf slice bounds.1

end Direct300.S8665
