import Direct300.Schedule

namespace Direct300.S5039

def slice : Slice := ⟨17752603735, 17755965606, 58661035391, 58672679341, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210117 := by decide +kernel

def plan : Schedule 17752603735 17755965606 58661035391 58672679341 :=
  .leaf slice bounds.1

end Direct300.S5039
