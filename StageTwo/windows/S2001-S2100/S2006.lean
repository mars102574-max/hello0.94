import Direct300.Schedule

namespace Direct300.S2006

def slice : Slice := ⟨7376154642, 7379658194, 23342429888, 23354074898, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218972 := by decide +kernel

def plan : Schedule 7376154642 7379658194 23342429888 23354074898 :=
  .leaf slice bounds.1

end Direct300.S2006
