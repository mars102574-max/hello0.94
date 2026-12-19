import Direct300.Schedule

namespace Direct300.S9197

def slice : Slice := ⟨31532128633, 31535404046, 107076577017, 107088220968, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204714 := by decide +kernel

def plan : Schedule 31532128633 31535404046 107076577017 107088220968 :=
  .leaf slice bounds.1

end Direct300.S9197
