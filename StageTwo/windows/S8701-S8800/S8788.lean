import Direct300.Schedule

namespace Direct300.S8788

def slice : Slice := ⟨30191186591, 30194468388, 102314201713, 102325845660, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205113 := by decide +kernel

def plan : Schedule 30191186591 30194468388 102314201713 102325845660 :=
  .leaf slice bounds.1

end Direct300.S8788
