import Direct300.Schedule

namespace Direct300.S8417

def slice : Slice := ⟨28972518255, 28975806129, 97994296482, 98005940431, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205493 := by decide +kernel

def plan : Schedule 28972518255 28975806129 97994296482 98005940431 :=
  .leaf slice bounds.1

end Direct300.S8417
