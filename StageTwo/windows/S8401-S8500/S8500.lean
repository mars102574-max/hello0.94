import Direct300.Schedule

namespace Direct300.S8500

def slice : Slice := ⟨29245354938, 29248641428, 98960744284, 98972388234, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205406 := by decide +kernel

def plan : Schedule 29245354938 29248641428 98960744284 98972388234 :=
  .leaf slice bounds.1

end Direct300.S8500
