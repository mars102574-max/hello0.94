import Direct300.Schedule

namespace Direct300.S2569

def slice : Slice := ⟨9337173492, 9340637944, 29898570196, 29910215207, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216529 := by decide +kernel

def plan : Schedule 9337173492 9340637944 29898570196 29910215207 :=
  .leaf slice bounds.1

end Direct300.S2569
