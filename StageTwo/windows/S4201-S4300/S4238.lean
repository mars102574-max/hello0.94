import Direct300.Schedule

namespace Direct300.S4238

def slice : Slice := ⟨15049717343, 15053105231, 49334090933, 49345735941, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211743 := by decide +kernel

def plan : Schedule 15049717343 15053105231 49334090933 49345735941 :=
  .leaf slice bounds.1

end Direct300.S4238
