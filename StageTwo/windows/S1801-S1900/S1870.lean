import Direct300.Schedule

namespace Direct300.S1870

def slice : Slice := ⟨6898910399, 6902425205, 21758708606, 21770353615, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219676 := by decide +kernel

def plan : Schedule 6898910399 6902425205 21758708606 21770353615 :=
  .leaf slice bounds.1

end Direct300.S1870
