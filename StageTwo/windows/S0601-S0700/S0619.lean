import Direct300.Schedule

namespace Direct300.S0619

def slice : Slice := ⟨2410230888, 2413928463, 7198299701, 7209931671, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231099 := by decide +kernel

def plan : Schedule 2410230888 2413928463 7198299701 7209931671 :=
  .leaf slice bounds.1

end Direct300.S0619
