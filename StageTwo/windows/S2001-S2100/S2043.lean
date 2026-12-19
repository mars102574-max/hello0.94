import Direct300.Schedule

namespace Direct300.S2043

def slice : Slice := ⟨7505733351, 7509233984, 23773295237, 23784940245, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218790 := by decide +kernel

def plan : Schedule 7505733351 7509233984 23773295237 23784940245 :=
  .leaf slice bounds.1

end Direct300.S2043
