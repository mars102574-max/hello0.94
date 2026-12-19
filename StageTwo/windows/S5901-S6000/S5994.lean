import Direct300.Schedule

namespace Direct300.S5994

def slice : Slice := ⟨20950697705, 20954034184, 69781007071, 69792651024, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208530 := by decide +kernel

def plan : Schedule 20950697705 20954034184 69781007071 69792651024 :=
  .leaf slice bounds.1

end Direct300.S5994
