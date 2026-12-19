import Direct300.Schedule

namespace Direct300.S8694

def slice : Slice := ⟨29882625891, 29885909201, 101219670469, 101231314417, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205207 := by decide +kernel

def plan : Schedule 29882625891 29885909201 101219670469 101231314417 :=
  .leaf slice bounds.1

end Direct300.S8694
