import Direct300.Schedule

namespace Direct300.S2819

def slice : Slice := ⟨10201455819, 10204905812, 32809822553, 32821467563, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215625 := by decide +kernel

def plan : Schedule 10201455819 10204905812 32809822553 32821467563 :=
  .leaf slice bounds.1

end Direct300.S2819
