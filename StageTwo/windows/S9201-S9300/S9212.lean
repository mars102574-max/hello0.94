import Direct300.Schedule

namespace Direct300.S9212

def slice : Slice := ⟨31581258231, 31584533415, 107251236261, 107262880208, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204699 := by decide +kernel

def plan : Schedule 31581258231 31584533415 107251236261 107262880208 :=
  .leaf slice bounds.1

end Direct300.S9212
