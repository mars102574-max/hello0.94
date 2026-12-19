import Direct300.Schedule

namespace Direct300.S4237

def slice : Slice := ⟨15046329419, 15049717343, 49322445922, 49334090933, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211746 := by decide +kernel

def plan : Schedule 15046329419 15049717343 49322445922 49334090933 :=
  .leaf slice bounds.1

end Direct300.S4237
