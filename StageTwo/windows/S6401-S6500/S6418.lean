import Direct300.Schedule

namespace Direct300.S6418

def slice : Slice := ⟨22363245144, 22366571725, 74718041619, 74729685570, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207912 := by decide +kernel

def plan : Schedule 22363245144 22366571725 74718041619 74729685570 :=
  .leaf slice bounds.1

end Direct300.S6418
