import Direct300.Schedule

namespace Direct300.S4602

def slice : Slice := ⟨16280574345, 16283949640, 53572629500, 53584273450, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210956 := by decide +kernel

def plan : Schedule 16280574345 16283949640 53572629500 53584273450 :=
  .leaf slice bounds.1

end Direct300.S4602
