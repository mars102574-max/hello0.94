import Direct300.Schedule

namespace Direct300.S2714

def slice : Slice := ⟨9838896235, 9842352124, 31587096564, 31598741575, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215994 := by decide +kernel

def plan : Schedule 9838896235 9842352124 31587096564 31598741575 :=
  .leaf slice bounds.1

end Direct300.S2714
