import Direct300.Schedule

namespace Direct300.S0598

def slice : Slice := ⟨2332514712, 2336218424, 6954028340, 6965660311, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 231482 := by decide +kernel

def plan : Schedule 2332514712 2336218424 6954028340 6965660311 :=
  .leaf slice bounds.1

end Direct300.S0598
