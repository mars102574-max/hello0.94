import Direct300.Schedule

namespace Direct300.S2013

def slice : Slice := ⟨7400677834, 7404180829, 23423944954, 23435589963, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218938 := by decide +kernel

def plan : Schedule 7400677834 7404180829 23423944954 23435589963 :=
  .leaf slice bounds.1

end Direct300.S2013
