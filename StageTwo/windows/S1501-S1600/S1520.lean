import Direct300.Schedule

namespace Direct300.S1520

def slice : Slice := ⟨5663045979, 5666594425, 17682955307, 17694600318, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221778 := by decide +kernel

def plan : Schedule 5663045979 5666594425 17682955307 17694600318 :=
  .leaf slice bounds.1

end Direct300.S1520
