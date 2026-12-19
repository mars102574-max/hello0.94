import Direct300.Schedule

namespace Direct300.S2083

def slice : Slice := ⟨7645698199, 7649195741, 24239095616, 24250740623, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218597 := by decide +kernel

def plan : Schedule 7645698199 7649195741 24239095616 24250740623 :=
  .leaf slice bounds.1

end Direct300.S2083
