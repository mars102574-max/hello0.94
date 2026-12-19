import Direct300.Schedule

namespace Direct300.S2346

def slice : Slice := ⟨8563030654, 8566509358, 27301733095, 27313378103, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217419 := by decide +kernel

def plan : Schedule 8563030654 8566509358 27301733095 27313378103 :=
  .leaf slice bounds.1

end Direct300.S2346
