import Direct300.Schedule

namespace Direct300.S1336

def slice : Slice := ⟨5008210775, 5011780487, 15540273571, 15551918582, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223107 := by decide +kernel

def plan : Schedule 5008210775 5011780487 15540273571 15551918582 :=
  .leaf slice bounds.1

end Direct300.S1336
