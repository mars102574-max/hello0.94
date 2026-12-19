import Direct300.Schedule

namespace Direct300.S5759

def slice : Slice := ⟨20165943708, 20169286004, 67044678963, 67056322910, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208894 := by decide +kernel

def plan : Schedule 20165943708 20169286004 67044678963 67056322910 :=
  .leaf slice bounds.1

end Direct300.S5759
