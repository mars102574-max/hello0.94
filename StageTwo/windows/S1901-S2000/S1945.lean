import Direct300.Schedule

namespace Direct300.S1945

def slice : Slice := ⟨7162285625, 7165794119, 22632084312, 22643729323, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219281 := by decide +kernel

def plan : Schedule 7162285625 7165794119 22632084312 22643729323 :=
  .leaf slice bounds.1

end Direct300.S1945
