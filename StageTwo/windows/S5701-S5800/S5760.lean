import Direct300.Schedule

namespace Direct300.S5760

def slice : Slice := ⟨20169286004, 20172628276, 67056322910, 67067966861, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208892 := by decide +kernel

def plan : Schedule 20169286004 20172628276 67056322910 67067966861 :=
  .leaf slice bounds.1

end Direct300.S5760
