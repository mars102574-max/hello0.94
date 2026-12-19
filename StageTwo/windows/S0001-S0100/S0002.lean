import Direct300.Schedule

namespace Direct300.S0002

def slice : Slice := ⟨5766770, 10970484, 11683488, 23349073, 11665585⟩

theorem bounds : slice.Valid ∧ slice.pages = 325233 := by decide +kernel

def plan : Schedule 5766770 10970484 11683488 23349073 :=
  .leaf slice bounds.1

end Direct300.S0002
