import Direct300.Schedule

namespace Direct300.S9304

def slice : Slice := ⟨31882511809, 31885785603, 108322479605, 108334123556, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204613 := by decide +kernel

def plan : Schedule 31882511809 31885785603 108322479605 108334123556 :=
  .leaf slice bounds.1

end Direct300.S9304
