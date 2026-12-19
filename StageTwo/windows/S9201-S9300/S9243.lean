import Direct300.Schedule

namespace Direct300.S9243

def slice : Slice := ⟨31682781896, 31686056611, 107612198690, 107623842643, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 204670 := by decide +kernel

def plan : Schedule 31682781896 31686056611 107612198690 107623842643 :=
  .leaf slice bounds.1

end Direct300.S9243
