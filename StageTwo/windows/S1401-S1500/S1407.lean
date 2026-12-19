import Direct300.Schedule

namespace Direct300.S1407

def slice : Slice := ⟨5261357700, 5264918848, 16367069240, 16378714251, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222572 := by decide +kernel

def plan : Schedule 5261357700 5264918848 16367069240 16378714251 :=
  .leaf slice bounds.1

end Direct300.S1407
