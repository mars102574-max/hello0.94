import Direct300.Schedule

namespace Direct300.S1272

def slice : Slice := ⟨4779486464, 4783064332, 14794992969, 14806637978, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223617 := by decide +kernel

def plan : Schedule 4779486464 4783064332 14794992969 14806637978 :=
  .leaf slice bounds.1

end Direct300.S1272
