import Direct300.Schedule

namespace Direct300.S2704

def slice : Slice := ⟨9804334193, 9807790656, 31470646468, 31482291479, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216029 := by decide +kernel

def plan : Schedule 9804334193 9807790656 31470646468 31482291479 :=
  .leaf slice bounds.1

end Direct300.S2704
