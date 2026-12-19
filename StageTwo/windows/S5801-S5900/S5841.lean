import Direct300.Schedule

namespace Direct300.S5841

def slice : Slice := ⟨20439928424, 20443268661, 67999482814, 68011126762, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208765 := by decide +kernel

def plan : Schedule 20439928424 20443268661 67999482814 68011126762 :=
  .leaf slice bounds.1

end Direct300.S5841
