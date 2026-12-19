import Direct300.Schedule

namespace Direct300.S6416

def slice : Slice := ⟨22356591916, 22359918541, 74694753722, 74706397670, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207915 := by decide +kernel

def plan : Schedule 22356591916 22359918541 74694753722 74706397670 :=
  .leaf slice bounds.1

end Direct300.S6416
