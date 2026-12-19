import Direct300.Schedule

namespace Direct300.S8867

def slice : Slice := ⟨30450399461, 30453680001, 103234073714, 103245717666, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205034 := by decide +kernel

def plan : Schedule 30450399461 30453680001 103234073714 103245717666 :=
  .leaf slice bounds.1

end Direct300.S8867
