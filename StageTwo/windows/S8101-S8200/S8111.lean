import Direct300.Schedule

namespace Direct300.S8111

def slice : Slice := ⟨27965630696, 27968923804, 94431247965, 94442891912, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205820 := by decide +kernel

def plan : Schedule 27965630696 27968923804 94431247965 94442891912 :=
  .leaf slice bounds.1

end Direct300.S8111
