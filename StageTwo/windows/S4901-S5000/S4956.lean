import Direct300.Schedule

namespace Direct300.S4956

def slice : Slice := ⟨17473465842, 17476830163, 57694587590, 57706231540, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210271 := by decide +kernel

def plan : Schedule 17473465842 17476830163 57694587590 57706231540 :=
  .leaf slice bounds.1

end Direct300.S4956
