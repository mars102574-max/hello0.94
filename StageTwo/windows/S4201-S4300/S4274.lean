import Direct300.Schedule

namespace Direct300.S4274

def slice : Slice := ⟨15171659146, 15175045769, 49753311273, 49764956282, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211664 := by decide +kernel

def plan : Schedule 15171659146 15175045769 49753311273 49764956282 :=
  .leaf slice bounds.1

end Direct300.S4274
