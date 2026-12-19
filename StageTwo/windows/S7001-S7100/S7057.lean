import Direct300.Schedule

namespace Direct300.S7057

def slice : Slice := ⟨24484500940, 24487813871, 82158525291, 82170169242, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207059 := by decide +kernel

def plan : Schedule 24484500940 24487813871 82158525291 82170169242 :=
  .leaf slice bounds.1

end Direct300.S7057
