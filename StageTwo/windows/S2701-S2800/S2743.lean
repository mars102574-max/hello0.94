import Direct300.Schedule

namespace Direct300.S2743

def slice : Slice := ⟨9939093815, 9942548051, 31924801837, 31936446848, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215890 := by decide +kernel

def plan : Schedule 9939093815 9942548051 31924801837 31936446848 :=
  .leaf slice bounds.1

end Direct300.S2743
