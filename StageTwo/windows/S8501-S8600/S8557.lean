import Direct300.Schedule

namespace Direct300.S8557

def slice : Slice := ⟨29432658437, 29435943985, 99624449399, 99636093350, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205347 := by decide +kernel

def plan : Schedule 29432658437 29435943985 99624449399 99636093350 :=
  .leaf slice bounds.1

end Direct300.S8557
