import Direct300.Schedule

namespace Direct300.S1544

def slice : Slice := ⟨5748179083, 5751724963, 17962435532, 17974080541, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221618 := by decide +kernel

def plan : Schedule 5748179083 5751724963 17962435532 17974080541 :=
  .leaf slice bounds.1

end Direct300.S1544
