import Direct300.Schedule

namespace Direct300.S5993

def slice : Slice := ⟨20947361203, 20950697705, 69769363123, 69781007071, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208532 := by decide +kernel

def plan : Schedule 20947361203 20950697705 69769363123 69781007071 :=
  .leaf slice bounds.1

end Direct300.S5993
