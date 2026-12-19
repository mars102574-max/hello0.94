import Direct300.Schedule

namespace Direct300.S1582

def slice : Slice := ⟨5882848687, 5886390594, 18404945890, 18416590902, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221370 := by decide +kernel

def plan : Schedule 5882848687 5886390594 18404945890 18416590902 :=
  .leaf slice bounds.1

end Direct300.S1582
