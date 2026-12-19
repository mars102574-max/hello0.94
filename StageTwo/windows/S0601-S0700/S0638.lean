import Direct300.Schedule

namespace Direct300.S0638

def slice : Slice := ⟨2480436306, 2484128522, 7419307124, 7430939093, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230764 := by decide +kernel

def plan : Schedule 2480436306 2484128522 7419307124 7430939093 :=
  .leaf slice bounds.1

end Direct300.S0638
