import Direct300.Schedule

namespace Direct300.S7066

def slice : Slice := ⟨24514316585, 24517629333, 82263320836, 82274964784, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207047 := by decide +kernel

def plan : Schedule 24514316585 24517629333 82263320836 82274964784 :=
  .leaf slice bounds.1

end Direct300.S7066
